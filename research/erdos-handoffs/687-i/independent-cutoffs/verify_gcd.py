"""Second replay. Takes only cutoff, left endpoint and gap; no residue or search data."""
import json
from math import gcd, prod
from pathlib import Path

def verify(rows):
    moduli = {}
    for label, cutoff, raw_left, gap in rows:
        if cutoff not in moduli:
            flags = [True] * (cutoff + 1)
            flags[0] = flags[1] = False
            for p in range(2, cutoff+1):
                if flags[p]:
                    for multiple in range(p*p,cutoff+1,p):
                        flags[multiple] = False
            moduli[cutoff] = prod(i for i in range(cutoff+1) if flags[i])
        modulus = moduli[cutoff]
        left = int(raw_left)
        if not 0<=left<modulus or gcd(left,modulus)!=1 or gcd(left+gap,modulus)!=1:
            raise ValueError(f'Incorrect endpoints for {label} at {cutoff}')
        for m in range(left+1,left+gap):
            if gcd(m,modulus)==1:
                raise ValueError(f'Interior failure for {label} at {cutoff}, offset {m-left}')
        print(f'{label}, cutoff {cutoff}, gap {gap}: both endpoints and {gap-1} interior gcds pass.')

if __name__ == '__main__':
    verify(json.loads(Path(__file__).with_name('endpoints.json').read_text()))
