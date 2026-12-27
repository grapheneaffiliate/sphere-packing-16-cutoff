"""Confirm that the Lean table is the signed digit encoding of the prices in the JSON file."""
import json
from pathlib import Path
from hashlib import sha256

def require(p):
    if not p:raise ValueError("Table binding did not match")
def encoded(a):
    return [(v,4624-b-17*c-289*d) for _,b,c,d,v in a]
def test(raw,s):
    require(sha256(raw).hexdigest()=="abedc9ec7822f12c7b40f0ae9563df14fcfeffb8d84838b6665e52269c96bd74")
    o=json.loads(raw)
    for i in range(2):
        name=f'price27set{i}'
        exp=f'def {name} : Kernel := ⟨[\n    '+',\n    '.join(
            f'({v},{j})' for v,j in encoded(o['rows'][i]))+'],\n    '+str(o['clique32'][i])+'⟩'
        require(s.count(exp)==1)
    require(s.count('def price27 : PairTest :=\n  ⟨'+str(o['cutoff'])+', ⟨price27set0, ')==1)
    require(str(o['scale']) in s and str(o['chord']) in s)
    require(s.count('theorem price27_base : budgets price27 104977 := by decide +kernel')==1)
def main():
    root=Path(__file__).resolve().parent
    raw=(root/'odd27.json').read_bytes()
    s=(root/'lean/DataOdd.lean').read_text()
    test(raw,s)
    for what in [s.replace('price27set0 : Kernel := ⟨[','price27set0 : Kernel := ⟨[(1,1),'),s.replace('27, ⟨price27set','25, ⟨price27set'),s.replace('104977','104976')]:
        try:test(raw,what)
        except ValueError:continue
        raise ValueError('Accepted altered Lean binding')
    print("PASS signed table binding. REJECT three changed Lean inputs")
if __name__=='__main__':main()
