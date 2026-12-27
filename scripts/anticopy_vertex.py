# usage: scripts/anticopy_vertex.py SRC_SUFFIX  (copies UVCancelVertexLeft<S>.lean -> UVCancelAntiVertexLeft<S>.lean)
import re,sys
import os
S=sys.argv[1]; d=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'DISFact', 'Assembly') + '/'
src=open(d+'UVCancelVertexLeft'+S+'.lean').read()
# split into blocks at blank lines
blocks=src.split('\n\n')
out=[]
for b in blocks:
    m=re.search(r'^(theorem|lemma|def|noncomputable def|abbrev|instance)\s', b, re.M)
    if m:
        head=b[m.start():]
        sig=head.split(':=')[0]
        if 'vertexLeft' not in sig and 'VertexLeft' not in sig:
            continue  # generic: reuse original
    out.append(b)
s='\n\n'.join(out)
def imp(mm):
    n=mm.group(1)
    return 'import DISFact.Assembly.UVCancelVertexLeft'+S+'\nimport DISFact.Assembly.UVCancelAntiVertexLeft'+n if n else mm.group(0)
s=re.sub(r'^import DISFact\.Assembly\.UVCancelVertexLeft(\w*)$', lambda mm: 'import DISFact.Assembly.UVCancelAntiVertexLeft'+mm.group(1), s, flags=re.M)
s=s.replace('\n\n/-!', '\nimport DISFact.Assembly.UVCancelVertexLeft'+S+'\n\n/-!',1)
s=re.sub(r'(\b|(?<=_))vertexLeft','antiVertexLeft',s)
s=re.sub(r'\bVertexLeft','AntiVertexLeft',s)
s=re.sub(r'\*\*\[R\.15a\.3\.p3\.([A-Za-z0-9.]+)\]',r'**[R.15a.3.p3.\1.anti]',s)
s=s.replace('\n-/\n','\n\nantiVertexLeft copy (field duality, B62 "Other vertex skeletons").\n-/\n',1)
open(d+'UVCancelAntiVertexLeft'+S+'.lean','w').write(s)
