"""Generate kernel computations for the A211384 short-gap obstruction."""

from argparse import ArgumentParser
from pathlib import Path

START, STOP = 35, 1_250_001
BATCH, STEP = 50_000, 10_000
N = (STOP - START + BATCH - 1) // BATCH
NS = "A211384Prong"


def block(i):
    start = START + i * BATCH
    length = min(BATCH, STOP - start)
    yield "import A211384ProngScan\n"
    yield f"namespace {NS}"
    yield "set_option maxRecDepth 48000"
    yield "set_option maxHeartbeats 160000000\n"
    done = 0
    if i == 0:
        done = 5000
        prev = "segment5000"
    while done < length:
        size = min(STEP, length - done)
        name = f"part{done}" if done + size < length else f"range{i:02}"
        private = "private " if done + size < length else ""
        yield f"{private}theorem {name} : segment {start} {done+size}=true := by"
        if done == 0:
            yield "  decide +kernel\n"
        else:
            yield f"  exact segment_add (v:={size}) {prev} (by decide +kernel)\n"
        prev = name
        done += size
    yield f"end {NS}"


def complete():
    for i in range(N):
        yield f"import A211384ProngBatch{i:02}"
    yield f"\nnamespace {NS}\n"
    yield f"theorem uniform : segment {START} {STOP-START}=true := by"
    yield "  have h := range00"
    for i in range(1, N):
        yield f"  have h := segment_add h range{i:02}"
    yield "  exact h\n"
    yield "#print axioms uniform"
    yield f"end {NS}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    folder = parser.parse_args().output
    folder.mkdir(parents=True, exist_ok=True)
    for i in range(N):
        path = folder / f"A211384ProngBatch{i:02}.lean"
        path.write_text("\n".join(block(i)) + "\n")
    (folder / "A211384ProngComplete.lean").write_text("\n".join(complete()) + "\n")


if __name__ == "__main__":
    main()
