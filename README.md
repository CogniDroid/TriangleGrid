# TriangleGrid

These are my proofs in [Lean 4](https://lean-lang.org) for my documents on half-duality, most of them for *The Triangle Grid: Mirrors, Flips and Half-Turns*.

The documents ask whether negation has a half: a step that, done twice, gives negation. Here I look at that question in pictures. I put signs on the corners of triangles, in a flat field, on pyramids, cubes and cones, and ask which turns of a figure flip every sign, and whether some turn can be half of such a flip. Beside that, the four positions of a thing as a ring: the three ways to swap them, how a point of view meets its neighbours, and how contexts sit on the ring.

Most proofs cover finite stages only, a given number of triangles or cells. They do not reach the limits the documents speak of, such as a cone with endlessly many fields. One file does reach the whole, endless packing of octahedra and tetrahedra: `Layered.lean` proves that every sign pattern keeping the triangle rule there is layered, a chessboard in every layer across one axis.

That result is not new. The points of this packing form the face-centred cubic lattice, and the triangle rule is the ground-state condition of the nearest-neighbour Ising antiferromagnet on it, whose ground states have been known to be layered since A. Danielian, "Ground State of an Ising Face-Centered Cubic Lattice", *Physical Review Letters* 6, 670 (1961), [doi:10.1103/PhysRevLett.6.670](https://doi.org/10.1103/PhysRevLett.6.670); see also Danielian, *Physical Review* 133, A1344 (1964), and, for the count, R. Stübel and W. Janke, [arXiv:1810.05006](https://arxiv.org/abs/1810.05006) (2018). What the file adds is a machine-checked proof.

## License

Apache License 2.0; see `LICENSE`.
