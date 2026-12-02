# Integer only procedural generation 

Yes, several integer-only procedural generation methods rely on discrete dynamical systems and modular arithmetic to create guaranteed loops, closed paths, and repeating patterns. Because these systems operate over finite integer sets, the Pigeonhole Principle guarantees that every sequence must eventually cycle back onto itself.

1. Linear Feedback Shift Registers (LFSRs)

An LFSR is a shift register whose input bit is a linear function (usually XOR) of its previous state.
• The Loop Property By choosing specific tap positions based on primitive polynomials over GF(2), a maximal-length LFSR of n bits cycles through every single integer from 1 to \(2^n - 1\) in a seemingly random order before repeating.
• Procedural Uses: Games like Elite and Pitfall! used LFSRs to generate entire galaxies and jungle screens from a single seed. Because it visits every state once without collision, you can use it to place unique loot, generate non-repeating dungeon room IDs, or create reversible world traversal (stepping forward generates the next room, stepping backward returns to the previous one).

2. Linear Congruential Generators (LCGs) & Hull-Dobell Theorem

LCGs follow the recurrence relation \(X_{n+1} = (aX_n + c) \bmod m\).
• The Loop Property Under the Hull-Dobell Theorem, if you pick your multiplier a, increment c, and modulus m to meet three specific divisibility rules, the generator forms a single giant loop of length m.
• Procedural Uses You can map a 1D LCG loop onto a 2D grid to shuffle tile placements, distribute resources evenly across chunks, or create "pseudo-random" patrol paths that are guaranteed to visit every waypoint exactly once before restarting.

3. Modular Multiplication Circles (Cardioid & Nephroid Loops)

This method maps integers around a circle of size N and connects each integer i to \((i \times k) \bmod N\).
• The Loop Property Depending on the greatest common divisor of k and N, the connections decompose into distinct, closed geometric orbits (cycles). Visually, the overlapping integer chords form envelopes of cardioids, nephroids, and star polygons.
• Procedural Uses Developers use these modular orbits to generate arcane magic circles, sci-fi orbital mechanics, lockpicking minigames, and interconnected teleporter networks where every portal eventually loops back to the start.

4. Discrete Arnold’s Cat Map (Chaotic Torus Automorphisms)

This is a 2D integer matrix transformation applied to grid coordinates: \((x', y') = ((2x + y) \bmod N, (x + y) \bmod N)\).
• The Loop Property Although the transformation violently scrambles a 2D grid into apparent white noise after just a few iterations, it is strictly periodic. After a predictable number of steps (bounded by 3N), the grid magically unscrambles back into its exact original state.
• Procedural Uses: It works well for spatial hashing, deterministic tile shuffling, and time-loop puzzle mechanics where a room's layout scrambles each turn before resetting on a fixed cycle.

5. Gaussian Integer Walks & Eisenstein Spirals

Instead of standard 1D integers, you can step through complex integers of the form a + bi (Gaussian) or a + bω (Eisenstein, using a 60-degree hexagonal basis).
• The Loop Property By applying modular arithmetic or prime-checking rules to determine turn angles (such as turning 90 degrees whenever a Gaussian integer is prime), walks frequently get trapped in intricate, self-avoiding closed loops and fractal-like polygons.
• Procedural Uses These walks naturally generate closed cave networks, symmetric island chains, and interlocking hexagonal road systems without needing collision-detection passes.
If you want to dive into one of these, let me know:
• Which algorithm sounds closest to what you're building (e.g., LFSRs for reversible exploration, Cat Maps for grid scrambling, or Modular Circles for network graphs)
• Whether you want a code snippet or an interactive visual simulation to test how the loops behave
