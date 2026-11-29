"""Step 4 (job cert2): the compare rule of the criteria, section 2.3, in exact whole numbers.

Pure Python, no ball arithmetic and no import of any other program. It takes two row results already
loaded as dicts: step 4's (mine) and the first tool's (cert1's row file, read as data only).
Every difference is returned as a line of text with both values; nothing is dropped.
"""

CERT1_UNIT_BITS = 256


def my_box_units(z, grid_bits):
    """A step 4 square as whole numbers in units of 2^-256: (xlo, xhi, ylo, yhi)."""
    sh = CERT1_UNIT_BITS - grid_bits
    w = 1 << (CERT1_UNIT_BITS + z["w_log2"])
    x = z["ix"] << sh
    y = z["iy"] << sh
    return x - w, x + w, y - w, y + w


def their_box_units(z):
    b = [int(v) for v in z["u_box_units"]]
    if not (b[0] <= b[1] and b[2] <= b[3]):
        raise ValueError("a cert1 box is not ordered (lo, hi, lo, hi)")
    return b[0], b[1], b[2], b[3]


def meets(a, b):
    """Two closed boxes share at least one point."""
    return not (a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2])


def inside(inner, outer):
    return outer[0] <= inner[0] and inner[1] <= outer[1] and outer[2] <= inner[2] and inner[3] <= outer[3]


def norm_site(s):
    if s is None:
        return None
    s = list(s)
    return s if s else None


def compare_row(mine, theirs):
    """Returns {"differences": [text], "boxes_met": n, "their_boxes_inside_mine": n, "word": ...}."""
    diffs = []
    p = mine.get("p")

    def d(text):
        diffs.append("p %s: %s" % (p, text))

    if not theirs.get("certified"):
        d("cert1's row is not certified in its own file (step 4 %s)" % ("certified" if mine.get("certified") else "not certified"))
    pairs = (("certified count", mine.get("count_sum"), theirs.get("certified_count")),
             ("box winding", mine.get("box_winding"), theirs.get("box_winding")),
             ("present poles in the box", mine.get("poles_in_box"), theirs.get("poles_in_box")),
             ("number of cells", mine.get("n_cells"), theirs.get("n_cells")),
             ("N0", mine.get("N0"), theirs.get("N0")))
    for name, a, b in pairs:
        if a != b:
            d("%s: step 4 %s, cert1 %s" % (name, a, b))

    tc = {}
    for c in theirs.get("cells", []):
        tc[(c["i"], c["j"])] = c
    mc = {}
    for c in mine.get("cells", []):
        mc[(c["i"], c["j"])] = c
    for key in sorted(set(tc) | set(mc)):
        a, b = mc.get(key), tc.get(key)
        if a is None or b is None:
            d("cell %s: present in %s only" % (list(key), "step 4" if b is None else "cert1"))
            continue
        for name, av, bv in (("site", norm_site(a.get("site")), norm_site(b.get("site"))),
                             ("pole word", a.get("pole"), b.get("pole")),
                             ("winding", a.get("W"), b.get("W")),
                             ("pole count", a.get("P"), b.get("P")),
                             ("count", a.get("count"), b.get("count")),
                             ("zero boxes", a.get("n_boxes"), b.get("n_boxes"))):
            if av != bv:
                d("cell %s %s: step 4 %s, cert1 %s" % (list(key), name, av, bv))

    gb = mine.get("grid_bits")
    my_boxes = [(tuple(z["cell"]), my_box_units(z, gb)) for z in mine.get("zeros", [])]
    th_boxes = []
    for z in theirs.get("zeros", []):
        if not z.get("proven"):
            d("cert1 zero %s is not proven in its own file" % z.get("index"))
            continue
        th_boxes.append((tuple(z["cell"]), their_box_units(z)))
    met_by = [0] * len(th_boxes)
    boxes_met = 0
    inside_n = 0
    for mi, (mcell, mb) in enumerate(my_boxes):
        hits = [ti for ti, (tcell, tb) in enumerate(th_boxes) if tcell == mcell and meets(mb, tb)]
        other = [ti for ti, (tcell, tb) in enumerate(th_boxes) if tcell != mcell and meets(mb, tb)]
        if other:
            d("step 4 square %d in cell %s meets a cert1 box of another cell" % (mi, list(mcell)))
        if len(hits) != 1:
            d("step 4 square %d in cell %s meets %d cert1 boxes of its cell (must be exactly 1); square units %s"
              % (mi, list(mcell), len(hits), list(mb)))
        else:
            boxes_met += 1
            if inside(th_boxes[hits[0]][1], mb):
                inside_n += 1
        for ti in hits:
            met_by[ti] += 1
    for ti, n in enumerate(met_by):
        if n != 1:
            d("cert1 box %d in cell %s is met by %d step 4 squares (must be exactly 1); box units %s"
              % (ti, list(th_boxes[ti][0]), n, list(th_boxes[ti][1])))

    if diffs:
        word = "DIFFERS" if mine.get("certified") else "NOT REACHED"
    else:
        word = "AGREES" if mine.get("certified") else "NOT REACHED"
    return {"differences": diffs, "boxes_met": boxes_met, "their_boxes_inside_mine": inside_n,
            "my_boxes": len(my_boxes), "their_boxes": len(th_boxes), "word": word}
