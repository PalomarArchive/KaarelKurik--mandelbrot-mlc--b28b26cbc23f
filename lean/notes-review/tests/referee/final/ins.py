# ins.py inspect FILE NAME...  : records, axioms, types decoded from the export itself
# ins.py swap FILE OUT NAME    : proof of NAME := proof of the last earlier theorem without universe parameters
# ins.py swap FILE OUT NAME DONOR : the same with the proof of DONOR; its statement must differ also after unfolding (NOT the case for the default donor of mandelbrot_locallyConnected)
# ins.py uncond FILE OUT NAME  : statement of NAME loses its first hypothesis, proof unchanged
import sys,json,collections
mode,F=sys.argv[1:3]
K=('axiom','thm','def','opaque','quot','inductive')
def nm(N,i):
    p=[]
    while i: i,s=N[i]; p.append(str(s))
    return '.'.join(reversed(p))
def decls():
    N={}
    with open(F,encoding='utf8') as f:
        for ln,l in enumerate(f):
            if l.startswith('{"in"') : r=json.loads(l); k='str' if 'str' in r else 'num'; v=r[k]; N[r['in']]=(v['pre'],v['str'] if k=='str' else v.get('i',v.get('num'))); continue
            if '"ie":' in l[-24:] or l.startswith('{"ie"') or l.startswith('{"il"'): continue
            yield ln,l,N
if mode=='inspect':
    want=set(sys.argv[3:]); cnt=collections.Counter(); ax=[]; found={}
    for ln,l,N in decls():
        k=next((k for k in K if l.startswith('{"%s"'%k)),None)
        if not k: cnt['other:'+l[:12]]+=1; continue
        cnt[k]+=1
        if k in('axiom','thm'):
            r=json.loads(l)[k]; n=nm(N,r['name'])
            if k=='axiom': ax.append(n)
            if n in want: found[n]=r['type']
            if 'sorry' in n: print('SORRY-NAME',n)
    print(dict(cnt)); print('axioms:',ax); print('missing:',sorted(want-set(found)))
    need=set(found.values()); E={}
    # ids of subterms are smaller, so read the expressions backwards
    import subprocess
    p=subprocess.Popen(['tac',F],stdout=subprocess.PIPE,text=True,encoding='utf8')
    for l in p.stdout:
        if '"ie":' not in l: continue
        i=l.rfind('"ie":') ; t=l[i+5:]; d=''
        for ch in t:
            if ch.isdigit(): d+=ch
            else: break
        if int(d) not in need: continue
        r=json.loads(l); E[r['ie']]=r
        for k,v in r.items():
            if isinstance(v,dict):
                for a in('fn','arg','type','body','value','struct','expr'):
                    if isinstance(v.get(a),int): need.add(v[a])
    def sh(i,b=()):
        r=E[i]
        if 'bvar' in r: return b[-1-r['bvar']] if r['bvar']<len(b) else '#%d'%r['bvar']
        if 'const' in r: return nm(N,r['const']['name'])
        if 'sort' in r: return 'Sort'
        if 'app' in r:
            a=[]
            while 'app' in E[i]: a.append(E[i]['app']['arg']); i=E[i]['app']['fn']
            return '('+' '.join([sh(i,b)]+[sh(x,b) for x in reversed(a)])+')'
        for k,s in(('forallE','∀'),('lam','λ')):
            if k in r: v=r[k]; n=nm(N,v['name']).split('.')[0] or '_'; return '(%s %s : %s, %s)'%(s,n,sh(v['type'],b),sh(v['body'],b+(n,)))
        return json.dumps(r)
    for n,t in found.items(): print('\n'+n,':',sh(t))
else:
    out,T=sys.argv[3:5]; last=None; hit=None
    for ln,l,N in decls():
        if l.startswith('{"thm"'):
            r=json.loads(l)
            if nm(N,r['thm']['name'])==T: hit=(ln,r); break
            if not r['thm']['levelParams'] and (len(sys.argv)<6 or nm(N,r['thm']['name'])==sys.argv[5]): last=(nm(N,r['thm']['name']),r['thm']['value'])
    ln,r=hit
    if mode=='swap': r['thm']['value']=last[1]; print('proof of',T,':= proof of',last[0])
    else:
        t=r['thm']['type']
        for l in open(F,encoding='utf8'):
            if l.rstrip().endswith('"ie":%d}'%t) or l.startswith('{"ie":%d,'%t): e=json.loads(l); break
        r['thm']['type']=e['forallE']['body']; print('statement of',T,': hypothesis dropped, type',t,'->',r['thm']['type'])
    with open(F,encoding='utf8') as f,open(out,'w',encoding='utf8') as g:
        for i,l in enumerate(f): g.write(json.dumps(r,separators=(',',':'),ensure_ascii=False)+'\n' if i==ln else l)
