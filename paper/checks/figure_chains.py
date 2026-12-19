"""Generates the picture-environment code of Figure 1 (the chains for n = 4096)."""
o = 4097
H = 230
rows = {'S': 1000, 'V': 500, 'B': 0}
segs = [('S', 2049, 2899, 1, r'$s_i$'), ('S', 2901, 3071, 0, r'$R_1$'), ('S', 3073, 3583, 1, r"$s'_j$"),
        ('S', 3585, 4095, 0, r'$R_2$'),
        ('V', 4098, 5798, 1, r'$v_i$'), ('V', 5802, 6342, 1, r'sixes'), ('V', 6346, 6350, 1, ''),
        ('V', 6354, 7166, 0, r'$W$'), ('V', 7170, 8190, 1, r"$v'_j$"),
        ('B', 4097, 4607, 1, r"$b'_j$"), ('B', 4609, 5151, 1, r'$\xi_i,\xi_i{+}2$'), ('B', 5153, 5799, 0, r"$M'$"),
        ('B', 5801, 6343, 1, r'sixes'), ('B', 6345, 6363, 1, ''), ('B', 6365, 6995, 0, r"$M''$"),
        ('B', 6997, 7575, 1, r'$b_i$'), ('B', 7577, 7577, 1, ''), ('B', 7579, 7849, 1, r'$b_i{+}2$'),
        ('B', 7851, 8191, 0, r'$U$')]
out = []
for ch, lo, hi, fam, lab in segs:
    if ch == 'S':
        lo, hi = 2 * lo, 2 * hi
    x = lo - o
    w = max(hi - lo + 2, 10)
    y = rows[ch]
    if fam:
        out.append(r'\put(%d,%d){\textcolor{black!20}{\rule{%d\unitlength}{%d\unitlength}}}' % (x, y, w, H))
    out.append(r'\put(%d,%d){\framebox(%d,%d){\scriptsize %s}}' % (x, y, w, H, lab))
print('\n'.join(out))
