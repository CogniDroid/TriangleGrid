# TriangleGrid

These are my proofs in [Lean 4](https://lean-lang.org) for my documents on half-duality, most of them for *The Triangle Grid: Mirrors, Flips and Half-Turns*.

The documents ask whether negation has a half: a step that, done twice, gives negation. Here I look at that question in pictures. I put signs on the corners of triangles, in a flat field, on pyramids, cubes and cones, and ask which turns of a figure flip every sign, and whether some turn can be half of such a flip. Beside that, the four positions of a thing as a ring: the three ways to swap them, how a point of view meets its neighbours, and how contexts sit on the ring.

Most proofs cover finite stages only, a given number of triangles or cells. They do not reach the limits the documents speak of, such as a cone with endlessly many fields. One file does reach the whole, endless packing of octahedra and tetrahedra: `Layered.lean` proves that every sign pattern keeping the triangle rule there is layered, a chessboard in every layer across one axis.

The result is known (Danielian, 1961); see *The Triangle Grid: Mirrors, Flips and Half-Turns*, section 3.

## License

Apache License 2.0; see `LICENSE`.
