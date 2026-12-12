"""Compare Foundry executable bytes without conflating the two source paths."""

import json
import sys
from pathlib import Path


def executable(runtime: bytes) -> bytes:
    metadata_size = int.from_bytes(runtime[-2:], 'big') + 2
    if metadata_size != 53 or len(runtime) != 11582:
        raise ValueError('unexpected runtime or metadata length')
    return runtime[:-metadata_size]


if __name__ == '__main__':
    artifact = json.loads(Path(sys.argv[1]).read_text())
    foundry = bytes.fromhex(artifact['deployedBytecode']['object'].removeprefix('0x'))
    pinned = bytes.fromhex(Path('artifacts/LeanSphincs.deployed.hex').read_text())
    if executable(foundry) != executable(pinned):
        raise SystemExit('Foundry executable bytes differ from the proven runtime')
    print('Foundry agrees on all 11,529 executable bytes; metadata excluded')
