"""Replay the numeric comparisons; optionally bind them to the original source bytes.
Run: python3 verify_source_comparisons.py [--weeks-zip file] [--peer-dir directory]
The peer directory may contain Temoin1223.json and Couverture1223_5181.json.
"""
import argparse
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weeks-zip', type=Path)
    parser.add_argument('--peer-dir', type=Path)
    args = parser.parse_args()
    data = json.loads((ROOT / 'source-comparisons.json').read_text())
    primes = [p for p in range(2, 1224) if all(p%d for d in range(2,isqrt(p)+1))]
    modulus = prod(primes)
    require(len(primes)==200 and primes[-1]==1223,'incorrect prime index')

    def check_gap(left,right):
        require(gcd(left,modulus)==gcd(right,modulus)==1,'endpoint is not coprime')
        require(all(gcd(n,modulus)>1 for n in range(left+1,right)),'interior has a hole')

    weeks = data['weeks']
    if args.weeks_zip:
        require(digest(args.weeks_zip.read_bytes())==weeks['sha256'],'wrong Weeks release')
        with ZipFile(args.weeks_zip) as z:
            names = {n for n in z.namelist() if '/H200LowerBound/' in n and n.endswith('_witness.json')}
            require(names=={entry['member'] for entry in weeks['entries']},'incomplete archive comparison')
            for entry in weeks['entries']:
                raw = z.read(entry['member'])
                require(digest(raw)==entry['sha256'],'archive member hash mismatch')
                original = json.loads(raw)
                require(original['h_index']==200 and original['tested_gap']==entry['tested_gap'],'wrong test')
                for prefix, (left,right,gap) in zip(('','reflected_'),entry['witnesses']):
                    require((int(left),int(right),gap)==(int(original[prefix+'coprime_x']),
                            int(original[prefix+'coprime_right']),original[prefix+'witnessed_gap']),'source differs')
    gaps=[]
    for entry in weeks['entries']:
        require(len(entry['witnesses'])==2,'missing reflection')
        for left,right,gap in entry['witnesses']:
            left,right=int(left),int(right)
            require(right-left==gap,'wrong gap')
            check_gap(left,right)
            gaps.append(gap)
    require(len(gaps)==16 and max(gaps)==5172,'wrong release comparison')
    print('Weeks: all eight H200LowerBound certificates and all reflections pass; largest gap 5172.')

    for entry in data['team']:
        y=entry['covered_length']
        residues=entry['residues']
        if args.peer_dir:
            raw=(args.peer_dir/entry['file']).read_bytes()
            require(digest(raw)==entry['sha256'],'peer file hash mismatch')
            original=json.loads(raw)['200']
            require((original['Y'],original['residues'])==(y,residues),'peer data differ')
        require(len(residues)==len(primes),'wrong residue count')
        left=0; step=1; mask=bytearray(y+1)
        for p,a in zip(primes,residues):
            require(type(a) is int and 0<=a<p,'invalid peer residue')
            for n in range(a or p,y+1,p):
                mask[n]=1
            left+=step*(((-a-left)*pow(step,-1,p))%p)
            step*=p
        require(step==modulus and all(mask[1:]),'peer interval not covered')
        check_gap(left,left+y+1)
        print(f"@{entry['author']} note {entry['board_note']}: length {y}, gap {y+1}.")
    old=data['earlier_project']
    check_gap(int(old['left_endpoint']), int(old['left_endpoint'])+old['length']+1)
    print('Earlier Fredrickson/Codex witness: length 5201, gap 5202.')


if __name__=='__main__':
    main()
