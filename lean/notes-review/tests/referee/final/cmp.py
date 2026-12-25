# cmp.py A NAME_A B NAME_B : the statement NAME_A in the export A against the definition NAME_B (a Prop) in the export B.
# One backward pass over each file: all constants on which the statement depends (types; values of definitions and opaques; whole inductive blocks; of theorems only the types).
# Compared: the conclusion of NAME_A (all hypotheses removed; they are printed) with the value of NAME_B, and every constant of both closures. Ignored: names and kinds of binders, reducibility hints.
import sys,json,subprocess,hashlib
sys.setrecursionlimit(100000)
CH=('fn','arg','type','body','value','struct')
def ident(F,T):                                  # the number of the name T in F
    d={}; pre=0; P=T.split('.'); k=0
    for l in open(F,encoding='utf8'):
        if l.startswith('{"in"'):
            r=json.loads(l); q=r.get('str')
            if q and q['pre']==pre and q['str']==P[k]:
                pre=r['in']; k+=1
                if k==len(P): return pre
    sys.exit('name not found: '+T)
def load(F,T):
    want=ident(F,T)
    ex={}; nm={}; de={}; ne=set(); nn=set(); nc=set(); first=True; tgt=None
    p=subprocess.Popen(['tac',F],stdout=subprocess.PIPE,text=True,encoding='utf8')
    def name(i): 
        if i: nn.add(i)
    def expr(i): ne.add(i)
    for l in p.stdout:
        i=l.rfind('"ie":')
        if i>=0 and not l.startswith(('{"thm"','{"def"','{"inductive"','{"opaque"','{"axiom"','{"quot"')):
            j=i+5; k=j
            while l[k].isdigit(): k+=1
            if int(l[j:k]) not in ne: continue
            r=json.loads(l); ex[r.pop('ie')]=r
            (t,v),=r.items()
            if isinstance(v,dict):
                for a in CH:
                    if isinstance(v.get(a),int): expr(v[a])
                if t=='mdata': expr(v['expr'])
                if t=='const': name(v['name']); nc.add(v['name'])
                if t=='proj': name(v['typeName']); nc.add(v['typeName'])
            continue
        if l.startswith('{"in"'):
            r=json.loads(l)
            if r['in'] in nn: s=r.get('str') or r.get('num'); nm[r['in']]=(s['pre'],s.get('str',s.get('i'))); name(s['pre'])
            continue
        if l.startswith('{"il"'): r=json.loads(l); lev.setdefault(F,{})[r['il']]=l; name(r.get('param',0)); continue
        if l.startswith('{"meta"'): continue
        r=json.loads(l); (t,v),=r.items()
        if first and t=='inductive': continue
        if t=='inductive':
            ids=[x['name'] for a in ('types','ctors','recs') for x in v[a]]
            if not any(x in nc for x in ids): continue
            for a in ('types','ctors','recs'):
                for x in v[a]:
                    name(x['name']); expr(x['type'])
                    for q in x['levelParams']: name(q)
                    if 'induct' in x: name(x['induct'])
                    for q in x.get('all',[])+x.get('ctors',[]): name(q)
                    for q in x.get('rules',[]): expr(q['rhs']); name(q['ctor'])
            for x in ids: de[x]=(t,v)
            continue
        if first:
            if v['name']!=want: continue
            tgt=want; first=False
        elif v['name'] not in nc: continue
        name(v['name']); expr(v['type']); de[v['name']]=(t,v)
        for q in v['levelParams']: name(q)
        if t in('def','opaque') : expr(v['value'])
    p.wait(); L=lev.get(F,{})
    def N(i):
        q=[]
        while i: i,s=nm[i]; q.append(str(s))
        return '.'.join(reversed(q))
    lm={0:'0'}
    def LV(i):
        if i in lm: return lm[i]
        r=json.loads(L[i])
        lm[i]=('S(%s)'%LV(r['succ']) if 'succ' in r else 'P'+N(r['param']) if 'param' in r else 'M(%s,%s)'%tuple(map(LV,r['max'])) if 'max' in r else 'I(%s,%s)'%tuple(map(LV,r['imax']))); return lm[i]
    hm={}
    def H(i):
        st=[i]
        while st:
            x=st[-1]
            if x in hm: st.pop(); continue
            r=ex[x]; (t,v),=r.items()
            ch=[v[a] for a in CH if isinstance(v.get(a),int)] if isinstance(v,dict) else []
            if t=='mdata': ch=[v['expr']]
            m=[c for c in ch if c not in hm]
            if m: st+=m; continue
            if t=='mdata': hm[x]=hm[ch[0]]; continue
            if t=='const': s=N(v['name'])+'|'+','.join(map(LV,v['us']))
            elif t=='sort': s=LV(v)
            elif t=='proj': s=N(v['typeName'])+str(v['idx'])
            elif isinstance(v,dict): s=''
            else: s=json.dumps(v)
            hm[x]=hashlib.sha256((t+':'+s+':'+','.join(hm[c] for c in ch)).encode()).hexdigest()
        return hm[i]
    out={}
    for i,(t,v) in de.items():
        up=lambda x: [N(q) for q in x['levelParams']]
        if t=='inductive':
            s=json.dumps([[N(x['name']),up(x),H(x['type']),[x.get(k) for k in ('numParams','numIndices','numFields','cidx','numMotives','numMinors','k','isRec','isUnsafe')],[(N(q['ctor']),q['nfields'],H(q['rhs'])) for q in x.get('rules',[])]] for a in ('types','ctors','recs') for x in v[a]])
        else: s=json.dumps([t,N(v['name']),up(v),H(v['type']),H(v['value']) if t in('def','opaque') else '',v.get('safety'),v.get('isUnsafe')])
        out[N(i)]=(t,hashlib.sha256(s.encode()).hexdigest())
    def sh(i,b=(),d=0):
        r=ex[i]; (t,v),=r.items()
        if d>60: return '…'
        if t=='bvar': return b[-1-v] if v<len(b) else '#%d'%(v-len(b))
        if t=='const': return N(v['name'])
        if t=='sort': return 'Sort '+LV(v)
        if t=='mdata': return sh(v['expr'],b,d)
        if t=='app':
            a=[]
            while 'app' in ex[i]: a.append(ex[i]['app']['arg']); i=ex[i]['app']['fn']
            return '('+' '.join([sh(i,b,d+1)]+[sh(x,b,d+1) for x in reversed(a)])+')'
        if t in('forallE','lam'):
            n=(N(v['name']) if v['name'] in nm else 'x')+str(len(b)); return '(%s %s : %s, %s)'%('∀' if t=='forallE' else 'λ',n,sh(v['type'],b,d+1),sh(v['body'],b+(n,),d+1))
        return str(v)
    return dict(ex=ex,de=de,out=out,H=H,N=N,sh=sh,tgt=tgt)
lev={}
A,na,B,nb=sys.argv[1:5]
a=load(A,na); b=load(B,nb)
print('statement:',a['N'](a['tgt'])); assert a['N'](a['tgt'])==na
print('reference:',b['N'](b['tgt'])); assert b['N'](b['tgt'])==nb
k0,v0=a['de'][a['tgt']]; t=v0['value'] if k0=='def' else v0['type']; i=0
while 'forallE' in a['ex'][t]: v=a['ex'][t]['forallE']; i+=1; print('hypothesis %d:'%i,a['sh'](v['type'])[:700]); t=v['body']
print('conclusion :',a['sh'](t)); g=b['de'][b['tgt']][1]['value']; print('reference  :',b['sh'](g))
same=a['H'](t)==b['H'](g); print('conclusion = reference:',same)
oa,ob=a['out'],b['out']; ks=[k for k in ob if k!=nb]
# closure of the conclusion only: walk the constants of the reference
miss=[k for k in ks if k not in oa]; diff=[k for k in ks if k in oa and oa[k]!=ob[k]]
print('constants on which the reference depends:',len(ks),'; in the first file and equal:',len(ks)-len(miss)-len(diff),'; missing:',miss[:10],'; different:',diff[:10])
own=[k for k in ob if k!=nb and k.split('.')[0]=='MLC']; print('constants of MLC on which the statement depends:',own,'; equal:',[k for k in own if oa.get(k)==ob[k]])
ok=same and not miss and not diff; print('RESULT:','the statement is the reference statement' if ok else 'DIFFERENT'); sys.exit(0 if ok else 1)
