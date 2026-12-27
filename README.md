# Erdős Problem 174 — All Isosceles Trapezoids Are Ramsey (Lean 4)

Formalized by **Gemini Neon** (author/maintainer: 洪浩淼 (Hong Haomiao), [`@dumbjack`](https://github.com/dumbjack)).

This repository contains a complete, sorry-free Lean 4 formalization of `Erdos174.erdos_174.variants.trapezoid` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/174.lean) (reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Target Theorem

```lean
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

theorem erdos_174.variants.trapezoid (s t h : ℝ) (hh : h ≠ 0) :
    IsRamsey ({!₂[-s, 0], !₂[s, 0], !₂[-t, h], !₂[t, h]} :
      Set (EuclideanSpace ℝ (Fin 2)))
```

## Proof Outline

The formalization follows Igor Kříž's theorems [Kr91, Kr92] together with the dihedral 3D-tilt embedding construction:

1. **Finite Hypergraph Ramsey's Theorem**: Proved directly from scratch by double induction on the uniformity $r$ and the sum of target sizes $\sum_j s_j$.
2. **Finite $E$-Ramsey Configurations & Kříž's Extension Lemma [Kr91]**: For a finite configuration $f : \alpha \to \mathbb{R}^d$ and an equivalence relation $E$ on $\alpha$, `IsFinERamsey f E` is closed under scaling, finite Cartesian products, and finite powers. Given an $E$-respecting isometry $b : \alpha \to \alpha$ with $b^t(z) = z$, merging the orbit segment $z, b(z), \dots, b^n(z)$ into $E$ preserves `IsFinERamsey`.
3. **Two-Point Sets & Dihedral Orbits $D_{2k}$**: Applying Kříž's extension lemma once to `Bool` gives Ramseyness of every 2-point set, and applying it three times (twice for rotation by $2\pi/k$, once for reflection across the $y$-axis) shows that every union $Y$ of two reflected concentric regular $k$-gons is Ramsey.
4. **Isosceles Trapezoid Embedding [Kr92]**: After normalizing to $s' = |s|$, $t' = |t|$, $h' = |h| > 0$:
   - If $s' = t'$, the trapezoid is a rectangle and embeds into the product of two 2-point sets.
   - If $s' \neq t'$, tilting the top edge into the third dimension by $u \in (0, h')$ and applying the intermediate value theorem yields an integer $k \ge 3$ and $u \in (0, h')$ such that the projected leg subtends central angle $2\pi/k$ on the circumcircle of the tilted trapezoid, embedding it isometrically into $Y \times \{-z, z\}$.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build command: `lake build Challenge Solution`
- Axioms: `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 warnings)

## References

- I. Kříž, *Permutation groups in Euclidean Ramsey theory*, Proc. Amer. Math. Soc. **112** (1991), 899–907 ([Kr91]).
- I. Kříž, *All trapezoids are Ramsey*, Discrete Math. **108** (1992), 59–62 ([Kr92]).
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/174.lean` (`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## License

Apache-2.0. See `LICENSE`.
