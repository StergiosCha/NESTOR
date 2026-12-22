#!/usr/bin/env python3
"""Turn result files from the annotation page into reviews/ files.

Usage (from the NESTOR folder):
    python phase1_nli_eval/evaluation/human_eval_sample/import_reviews.py path/to/nestor_review_A3_maria_p.json [more files ...]

Each input file holds one annotator's scores for many cells. This writes
    reviews/<cell>.<reviewer>.reviews.json
in the same format the Streamlit review app uses, so analysis/agreement.py
reads them unchanged. If a reviews file already exists for that reviewer and
cell, the items are merged and the newer score for an item wins.
"""
import json
import sys
from pathlib import Path

FIELDS = ("phenomenon_id", "soundness", "consistency")


def main(paths, reviews_dir="reviews"):
    out_dir = Path(reviews_dir)
    out_dir.mkdir(exist_ok=True)
    total = 0
    for p in paths:
        ex = json.loads(Path(p).read_text(encoding="utf-8"))
        if ex.get("tool") != "nestor-annotate" or "reviews" not in ex:
            print(f"SKIP {p}: not a results file from the annotation page")
            continue
        who = ex["reviewer"]
        n_items = 0
        for cell, items in ex["reviews"].items():
            target = out_dir / f"{cell}.{who}.reviews.json"
            have = json.loads(target.read_text(encoding="utf-8")) if target.exists() else {}
            for item_id, rec in items.items():
                if not all(isinstance(rec.get(f), int) for f in FIELDS):
                    continue
                old = have.get(item_id)
                if old and str(old.get("reviewed_at", "")) > str(rec.get("reviewed_at", "")):
                    continue
                have[item_id] = rec
                n_items += 1
            target.write_text(json.dumps(have, ensure_ascii=False, indent=2), encoding="utf-8")
        state = "complete" if ex.get("complete") else f"PARTIAL {ex.get('n_scored')}/{ex.get('n_assigned')}"
        print(f"{Path(p).name}: {who} (code {ex.get('code')}), {n_items} items into {len(ex['reviews'])} cells, {state}")
        total += n_items
    print(f"done: {total} item scores written under {out_dir}/")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    main(sys.argv[1:])
