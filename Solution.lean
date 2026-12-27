/-
Copyright 2026 Hong Haomiao (formalized by Gemini Neon).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 174 — All Trapezoids Are Ramsey

Formalized by **Gemini Neon** (author/maintainer: 洪浩淼 (Hong Haomiao), `@dumbjack`).

Proves `Erdos174.erdos_174.variants.trapezoid` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/174.lean`, reference commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), originally proved by I. Kříž [Kr92]
(using [Kr91] and the dihedral embedding construction as in Behague 2025).

## Proof Overview

1. **Finite Hypergraph Ramsey's Theorem**: Proved directly by double induction on
   uniformity `r` and target-size sum `∑ j, s j`.
2. **Finite `E`-Ramsey sets & Kříž's Extension Lemma [Kr91]**:
   For a finite configuration `f : α → ℝ^d` and equivalence relation `E` on `α`,
   `IsFinERamsey f E` is closed under scaling, finite products, and powers.
   If `b : α → α` is an `E`-respecting isometry of `f` with `b^[t] z = z`, then
   merging `z, b z, ..., b^[n] z` into `E` preserves `IsFinERamsey`.
3. **Dihedral orbits `D_{2k}` are Ramsey**: Applying Kříž's lemma three times
   (twice for rotation by `2π/k`, once for reflection across the `y`-axis) shows
   that any union `Y` of two reflected concentric regular `k`-gons is Ramsey.
4. **Isosceles trapezoid embedding**: For any isosceles trapezoid
   `{(±s, 0), (±t, h)}` (`h ≠ 0`), if `|s| = |t|` it is a rectangle (product of two
   2-point sets); if `|s| ≠ |t|`, tilting the top edge into the third dimension
   by `u ∈ (0, |h|)` yields a circumcircle whose leg central angle is `2π/k` for
   some integer `k ≥ 3`, embedding the trapezoid isometrically into `Y × {-z, z}`.
-/

@[expose] public section

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/-! ### Step 1: Finite Hypergraph Ramsey's Theorem -/

private lemma exists_finset_card_le {n m : ℕ} (h : m ≤ n) :
    ∃ s : Finset (Fin n), s.card = m := by
  have hle : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using h
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hle
  exact ⟨s, hs⟩

private lemma hypergraph_ramsey_aux :
    ∀ (r c : ℕ) (_hc : 0 < c) (s : Fin c → ℕ),
      ∃ m : ℕ, ∀ (τ : {P : Finset (Fin m) // P.card = r} → Fin c),
        ∃ (col : Fin c) (M : Finset (Fin m)), M.card = s col ∧
          ∀ (P : Finset (Fin m)) (hP : P.card = r), P ⊆ M → τ ⟨P, hP⟩ = col := by
  intro r
  induction r with
  | zero =>
    intro c hc s
    refine ⟨∑ j : Fin c, s j, fun τ => ?_⟩
    let col : Fin c := τ ⟨∅, Finset.card_empty⟩
    have hle : s col ≤ ∑ j : Fin c, s j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ col)
    obtain ⟨M, hM⟩ := exists_finset_card_le hle
    refine ⟨col, M, hM, fun P hP _ => ?_⟩
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    subst hPe
    rfl
  | succ r ihr =>
    intro c hc s
    suffices hN : ∀ (N : ℕ) (s : Fin c → ℕ), ∑ j : Fin c, s j = N →
        ∃ m : ℕ, ∀ (τ : {P : Finset (Fin m) // P.card = r + 1} → Fin c),
          ∃ (col : Fin c) (M : Finset (Fin m)), M.card = s col ∧
            ∀ (P : Finset (Fin m)) (hP : P.card = r + 1), P ⊆ M → τ ⟨P, hP⟩ = col by
      exact hN (∑ j : Fin c, s j) s rfl
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro s hsum
      by_cases hsmall : ∃ j : Fin c, s j ≤ r
      · obtain ⟨j, hj⟩ := hsmall
        refine ⟨r, fun τ => ?_⟩
        obtain ⟨M, hM⟩ := exists_finset_card_le hj
        refine ⟨j, M, hM, fun P hP hPM => ?_⟩
        have hle := Finset.card_le_card hPM
        omega
      · push Not at hsmall
        have hsub : ∀ j : Fin c, ∃ m_j : ℕ,
            ∀ (τ : {P : Finset (Fin m_j) // P.card = r + 1} → Fin c),
              ∃ (col : Fin c) (M : Finset (Fin m_j)),
                M.card = Function.update s j (s j - 1) col ∧
                ∀ (P : Finset (Fin m_j)) (hP : P.card = r + 1), P ⊆ M → τ ⟨P, hP⟩ = col := by
          intro j
          have hpos : 1 ≤ s j := by have := hsmall j; omega
          have hsum' : ∑ i : Fin c, Function.update s j (s j - 1) i < N := by
            rw [← hsum]
            have h1 := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j)
            have h2 := Finset.add_sum_erase Finset.univ
              (Function.update s j (s j - 1)) (Finset.mem_univ j)
            have heq : ∑ i ∈ Finset.univ.erase j, Function.update s j (s j - 1) i =
                ∑ i ∈ Finset.univ.erase j, s i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            simp only [Function.update_self] at h2
            omega
          exact ihN _ hsum' (Function.update s j (s j - 1)) rfl
        choose m_fun hm_fun using hsub
        obtain ⟨M0, hM0⟩ := ihr c hc m_fun
        refine ⟨M0 + 1, fun τ => ?_⟩
        let v : Fin (M0 + 1) := Fin.last M0
        let emb : Fin M0 ↪ Fin (M0 + 1) := Fin.castSuccEmb
        have hv_not_mem : ∀ (Q : Finset (Fin M0)), v ∉ Q.map emb := by
          intro Q hmem
          rw [Finset.mem_map] at hmem
          obtain ⟨a, -, ha⟩ := hmem
          exact Fin.castSucc_ne_last a ha
        let τ' : {Q : Finset (Fin M0) // Q.card = r} → Fin c := fun ⟨Q, hQ⟩ =>
          τ ⟨insert v (Q.map emb), by
            rw [Finset.card_insert_of_notMem (hv_not_mem Q), Finset.card_map, hQ]⟩
        obtain ⟨col, A, hAcard, hAmono⟩ := hM0 τ'
        let e : Fin (m_fun col) ≃o A := (A.orderIsoOfFin hAcard).symm.symm
        let embA : Fin (m_fun col) ↪ Fin (M0 + 1) :=
          ⟨fun x => emb (e x).1, fun x y hxy => e.injective (Subtype.ext (emb.injective hxy))⟩
        let τA : {P : Finset (Fin (m_fun col)) // P.card = r + 1} → Fin c := fun ⟨P, hP⟩ =>
          τ ⟨P.map embA, by rw [Finset.card_map, hP]⟩
        obtain ⟨col', B, hBcard, hBmono⟩ := hm_fun col τA
        by_cases hcc : col' = col
        · subst col'
          simp only [Function.update_self] at hBcard
          have hv_not_B : v ∉ B.map embA := by
            intro hmem
            rw [Finset.mem_map] at hmem
            obtain ⟨x, -, hx⟩ := hmem
            exact Fin.castSucc_ne_last (e x).1 hx
          refine ⟨col, insert v (B.map embA), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_not_B, Finset.card_map, hBcard]
            have := hsmall col
            omega
          · intro P hP hPM
            by_cases hvP : v ∈ P
            · let Q0 : Finset (Fin (M0 + 1)) := P.erase v
              have hQ0sub : Q0 ⊆ B.map embA := by
                intro x hx
                have hxne : x ≠ v := Finset.ne_of_mem_erase hx
                have hxM : x ∈ insert v (B.map embA) := hPM (Finset.mem_of_mem_erase hx)
                exact (Finset.mem_insert.mp hxM).resolve_left hxne
              let Q : Finset (Fin M0) :=
                B.filter (fun b => embA b ∈ Q0) |>.map
                  ⟨fun b => (e b).1, fun a b h => e.injective (Subtype.ext h)⟩
              have hQmap : Q.map emb = Q0 := by
                ext x
                simp only [Q, Finset.mem_map, Finset.mem_filter]
                constructor
                · rintro ⟨_, ⟨b, ⟨_, hb⟩, rfl⟩, rfl⟩
                  exact hb
                · intro hx
                  have hxB := hQ0sub hx
                  rw [Finset.mem_map] at hxB
                  obtain ⟨b, hbB, rfl⟩ := hxB
                  exact ⟨(e b).1, ⟨b, ⟨hbB, hx⟩, rfl⟩, rfl⟩
              have hQcard : Q.card = r := by
                have h1 : Q0.card = r := by
                  rw [Finset.card_erase_of_mem hvP, hP]
                  omega
                rw [← hQmap, Finset.card_map] at h1
                exact h1
              have hQsubA : Q ⊆ A := by
                intro a ha
                simp only [Q, Finset.mem_map, Finset.mem_filter] at ha
                obtain ⟨b, -, rfl⟩ := ha
                exact (e b).2
              have hPeq : P = insert v (Q.map emb) := by
                rw [hQmap, Finset.insert_erase hvP]
              have hτ := hAmono Q hQcard hQsubA
              have hEqSub : (⟨P, hP⟩ : {P : Finset (Fin (M0 + 1)) // P.card = r + 1}) =
                  ⟨insert v (Q.map emb), by
                    rw [Finset.card_insert_of_notMem (hv_not_mem Q), Finset.card_map, hQcard]⟩ :=
                Subtype.ext hPeq
              rw [hEqSub]
              exact hτ
            · have hPsub : P ⊆ B.map embA := by
                intro x hx
                have hxne : x ≠ v := fun h => hvP (h ▸ hx)
                exact (Finset.mem_insert.mp (hPM hx)).resolve_left hxne
              let P0 : Finset (Fin (m_fun col)) := B.filter (fun b => embA b ∈ P)
              have hP0map : P0.map embA = P := by
                ext x
                simp only [P0, Finset.mem_map, Finset.mem_filter]
                constructor
                · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
                · intro hx
                  obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.mp (hPsub hx)
                  exact ⟨b, ⟨hbB, hx⟩, rfl⟩
              have hP0card : P0.card = r + 1 := by
                have h1 := hP
                rw [← hP0map, Finset.card_map] at h1
                exact h1
              have hP0sub : P0 ⊆ B := Finset.filter_subset _ B
              have hτ := hBmono P0 hP0card hP0sub
              have hEqSub : (⟨P, hP⟩ : {P : Finset (Fin (M0 + 1)) // P.card = r + 1}) =
                  ⟨P0.map embA, by rw [Finset.card_map, hP0card]⟩ :=
                Subtype.ext hP0map.symm
              rw [hEqSub]
              exact hτ
        · rw [Function.update_of_ne hcc] at hBcard
          refine ⟨col', B.map embA, by rw [Finset.card_map, hBcard], fun P hP hPB => ?_⟩
          let P0 : Finset (Fin (m_fun col)) := B.filter (fun b => embA b ∈ P)
          have hP0map : P0.map embA = P := by
            ext x
            simp only [P0, Finset.mem_map, Finset.mem_filter]
            constructor
            · rintro ⟨b, ⟨_, hb⟩, rfl⟩; exact hb
            · intro hx
              obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.mp (hPB hx)
              exact ⟨b, ⟨hbB, hx⟩, rfl⟩
          have hP0card : P0.card = r + 1 := by
            have h1 := hP
            rw [← hP0map, Finset.card_map] at h1
            exact h1
          have hP0sub : P0 ⊆ B := Finset.filter_subset _ B
          have hτ := hBmono P0 hP0card hP0sub
          have hEqSub : (⟨P, hP⟩ : {P : Finset (Fin (M0 + 1)) // P.card = r + 1}) =
              ⟨P0.map embA, by rw [Finset.card_map, hP0card]⟩ :=
            Subtype.ext hP0map.symm
          rw [hEqSub]
          exact hτ

private lemma hypergraph_ramsey (r c s : ℕ) (hc : 0 < c) :
    ∃ m : ℕ, ∀ (τ : {P : Finset (Fin m) // P.card = r} → Fin c),
      ∃ (M : Finset (Fin m)) (col : Fin c), M.card = s ∧
        ∀ (P : Finset (Fin m)) (hP : P.card = r), P ⊆ M → τ ⟨P, hP⟩ = col := by
  obtain ⟨m, hm⟩ := hypergraph_ramsey_aux r c hc (fun _ => s)
  exact ⟨m, fun τ => let ⟨col, M, hM, hmono⟩ := hm τ; ⟨M, col, hM, hmono⟩⟩

/-! ### Step 2: Finite `E`-Ramsey Configurations, Products, Powers, and Kříž's Lemma -/

private def IsFinERamsey {α : Type} [Fintype α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) (E : α → α → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (N : ℕ) (S : Finset (EuclideanSpace ℝ (Fin N))),
    ∀ c : EuclideanSpace ℝ (Fin N) → Fin k,
      ∃ p : α → EuclideanSpace ℝ (Fin N),
        (∀ a, p a ∈ S) ∧
        (∀ a₁ a₂, dist (p a₁) (p a₂) = dist (f a₁) (f a₂)) ∧
        (∀ a₁ a₂, E a₁ a₂ → c (p a₁) = c (p a₂))

private lemma isFinERamsey_mono {α : Type} [Fintype α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} {E₁ E₂ : α → α → Prop}
    (hf : IsFinERamsey f E₁) (h : ∀ a₁ a₂, E₂ a₁ a₂ → E₁ a₁ a₂) :
    IsFinERamsey f E₂ := by
  intro k hk
  obtain ⟨N, S, hS⟩ := hf k hk
  refine ⟨N, S, fun c => ?_⟩
  obtain ⟨p, hpS, hpDist, hpCol⟩ := hS c
  exact ⟨p, hpS, hpDist, fun a₁ a₂ h2 => hpCol a₁ a₂ (h a₁ a₂ h2)⟩

private lemma isFinERamsey_of_isometry {α β : Type} [Fintype α] [Fintype β] {d₁ d₂ : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d₁)} {g : β → EuclideanSpace ℝ (Fin d₂)}
    {E : α → α → Prop}
    (hf : IsFinERamsey f E) (e : β → α)
    (hdist : ∀ b₁ b₂, dist (g b₁) (g b₂) = dist (f (e b₁)) (f (e b₂))) :
    IsFinERamsey g (fun b₁ b₂ => E (e b₁) (e b₂)) := by
  intro k hk
  obtain ⟨N, S, hS⟩ := hf k hk
  refine ⟨N, S, fun c => ?_⟩
  obtain ⟨p, hpS, hpDist, hpCol⟩ := hS c
  exact ⟨fun b => p (e b), fun b => hpS (e b),
    fun b₁ b₂ => by rw [hpDist, hdist],
    fun b₁ b₂ hE => hpCol (e b₁) (e b₂) hE⟩

private lemma isFinERamsey_eq {α : Type} [Fintype α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) :
    IsFinERamsey f Eq := by
  classical
  intro k _
  refine ⟨d, Finset.univ.image f, fun c => ?_⟩
  refine ⟨f, fun a => Finset.mem_image_of_mem f (Finset.mem_univ a),
    fun _ _ => rfl, fun _ _ h => h ▸ rfl⟩

private lemma isFinERamsey_smul {α : Type} [Fintype α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} {E : α → α → Prop}
    (hf : IsFinERamsey f E) {r : ℝ} :
    IsFinERamsey (fun a => r • f a) E := by
  classical
  intro k hk
  obtain ⟨N, S, hS⟩ := hf k hk
  refine ⟨N, S.image (fun x => r • x), fun c => ?_⟩
  obtain ⟨p, hpS, hpDist, hpCol⟩ := hS (fun x => c (r • x))
  refine ⟨fun a => r • p a,
    fun a => Finset.mem_image_of_mem _ (hpS a),
    fun a₁ a₂ => ?_,
    fun a₁ a₂ hE => hpCol a₁ a₂ hE⟩
  rw [dist_smul₀, dist_smul₀, hpDist a₁ a₂]

private noncomputable def appendVec {d₁ d₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

private lemma dist_appendVec_sq {d₁ d₂ : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    dist (appendVec x₁ y₁) (appendVec x₂ y₂) ^ 2 =
      dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [appendVec, Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [appendVec, Fin.append_right]

private lemma dist_appendVec {d₁ d₂ : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    dist (appendVec x₁ y₁) (appendVec x₂ y₂) =
      Real.sqrt (dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2) := by
  rw [← dist_appendVec_sq, Real.sqrt_sq dist_nonneg]

private lemma isFinERamsey_prod {α β : Type} [Fintype α] [Fintype β] {d₁ d₂ : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d₁)} {g : β → EuclideanSpace ℝ (Fin d₂)}
    {E₁ : α → α → Prop} {E₂ : β → β → Prop}
    (hf : IsFinERamsey f E₁) (hg : IsFinERamsey g E₂) :
    IsFinERamsey (fun p : α × β => appendVec (f p.1) (g p.2))
      (fun p q => E₁ p.1 q.1 ∧ E₂ p.2 q.2) := by
  classical
  intro k hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let k₂ : ℕ := Fintype.card (α → Fin k)
  have hk₂ : 1 ≤ k₂ := Fintype.card_pos
  let eCol₂ : (α → Fin k) ≃ Fin k₂ := Fintype.equivFin (α → Fin k)
  obtain ⟨N₂, S₂, hS₂⟩ := hg k₂ hk₂
  let k₁ : ℕ := Fintype.card (S₂ → Fin k)
  have hk₁ : 1 ≤ k₁ := Fintype.card_pos
  let eCol₁ : (S₂ → Fin k) ≃ Fin k₁ := Fintype.equivFin (S₂ → Fin k)
  obtain ⟨N₁, S₁, hS₁⟩ := hf k₁ hk₁
  refine ⟨N₁ + N₂, (S₁ ×ˢ S₂).image (fun xy => appendVec xy.1 xy.2), fun c => ?_⟩
  let C₁ : EuclideanSpace ℝ (Fin N₁) → Fin k₁ := fun x =>
    eCol₁ (fun y : S₂ => c (appendVec x y.1))
  obtain ⟨p₁, hp₁S, hp₁Dist, hp₁Col⟩ := hS₁ C₁
  let C₂ : EuclideanSpace ℝ (Fin N₂) → Fin k₂ := fun y =>
    eCol₂ (fun a : α => c (appendVec (p₁ a) y))
  obtain ⟨p₂, hp₂S, hp₂Dist, hp₂Col⟩ := hS₂ C₂
  refine ⟨fun ab => appendVec (p₁ ab.1) (p₂ ab.2), ?_, ?_, ?_⟩
  · intro ab
    exact Finset.mem_image.mpr
      ⟨(p₁ ab.1, p₂ ab.2), Finset.mem_product.mpr ⟨hp₁S ab.1, hp₂S ab.2⟩, rfl⟩
  · intro ab₁ ab₂
    rw [dist_appendVec, dist_appendVec, hp₁Dist, hp₂Dist]
  · intro ab₁ ab₂ ⟨h1, h2⟩
    have hfn₁ : (fun y : S₂ => c (appendVec (p₁ ab₁.1) y.1)) =
        (fun y : S₂ => c (appendVec (p₁ ab₂.1) y.1)) :=
      eCol₁.injective (hp₁Col ab₁.1 ab₂.1 h1)
    have hstep₁ : c (appendVec (p₁ ab₁.1) (p₂ ab₁.2)) =
        c (appendVec (p₁ ab₂.1) (p₂ ab₁.2)) :=
      congrFun hfn₁ ⟨p₂ ab₁.2, hp₂S ab₁.2⟩
    have hfn₂ : (fun a : α => c (appendVec (p₁ a) (p₂ ab₁.2))) =
        (fun a : α => c (appendVec (p₁ a) (p₂ ab₂.2))) :=
      eCol₂.injective (hp₂Col ab₁.2 ab₂.2 h2)
    have hstep₂ : c (appendVec (p₁ ab₂.1) (p₂ ab₁.2)) =
        c (appendVec (p₁ ab₂.1) (p₂ ab₂.2)) :=
      congrFun hfn₂ ab₂.1
    exact hstep₁.trans hstep₂

private noncomputable def powVec {d m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (m * d)) :=
  WithLp.toLp 2 (fun idx =>
    v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

private lemma dist_powVec_sq {d m : ℕ}
    (v₁ v₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dist (powVec v₁) (powVec v₂) ^ 2 = ∑ r : Fin m, dist (v₁ r) (v₂ r) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  have h1 : (∑ i : Fin (m * d), dist (powVec v₁ i) (powVec v₂ i) ^ 2) =
      ∑ p : Fin m × Fin d, dist (v₁ p.1 p.2) (v₂ p.1 p.2) ^ 2 := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_
    simp [powVec]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [EuclideanSpace.dist_sq_eq]

private lemma dist_powVec {d m : ℕ}
    (v₁ v₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dist (powVec v₁) (powVec v₂) = Real.sqrt (∑ r : Fin m, dist (v₁ r) (v₂ r) ^ 2) := by
  rw [← dist_powVec_sq, Real.sqrt_sq dist_nonneg]

private lemma isFinERamsey_pow {α : Type} [Fintype α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} {E : α → α → Prop}
    (hf : IsFinERamsey f E) (m : ℕ) :
    IsFinERamsey (fun x : Fin m → α => powVec (fun r => f (x r)))
      (fun x y => ∀ r : Fin m, E (x r) (y r)) := by
  induction m with
  | zero =>
    intro k _
    refine ⟨0, {0}, fun c => ?_⟩
    refine ⟨fun _ => 0, fun _ => Finset.mem_singleton_self 0, fun x y => ?_, fun _ _ _ => rfl⟩
    have hxy : x = y := funext fun r => Fin.elim0 r
    subst hxy
    simp
  | succ m ih =>
    have hprod := isFinERamsey_prod ih hf
    let e : (Fin (m + 1) → α) → (Fin m → α) × α := fun x =>
      (fun r => x r.castSucc, x (Fin.last m))
    have hdist : ∀ x y : Fin (m + 1) → α,
        dist (powVec (fun r => f (x r))) (powVec (fun r => f (y r))) =
          dist (appendVec (powVec (fun r => f ((e x).1 r))) (f (e x).2))
               (appendVec (powVec (fun r => f ((e y).1 r))) (f (e y).2)) := by
      intro x y
      rw [dist_powVec, dist_appendVec, dist_powVec_sq, Fin.sum_univ_castSucc]
    have hres := isFinERamsey_of_isometry hprod e hdist
    refine isFinERamsey_mono hres fun x y hxy => ?_
    exact ⟨fun r => hxy r.castSucc, hxy (Fin.last m)⟩

private def krizRel {α : Type} (E : α → α → Prop) (b : α → α) (z : α) (n : ℕ) :
    α → α → Prop :=
  Relation.EqvGen (fun x y => E x y ∨ ∃ i < n, x = b^[i] z ∧ y = b^[i + 1] z)

private lemma krizRel_of_E {α : Type} {E : α → α → Prop} {b : α → α} {z : α} {n : ℕ}
    {x y : α} (h : E x y) : krizRel E b z n x y :=
  Relation.EqvGen.rel x y (Or.inl h)

private lemma krizRel_iterate_le {α : Type} {E : α → α → Prop} {b : α → α} {z : α}
    {n i : ℕ} (hi : i ≤ n) : krizRel E b z n z (b^[i] z) := by
  induction i with
  | zero => exact Relation.EqvGen.refl z
  | succ i ih =>
    have hstep : krizRel E b z n (b^[i] z) (b^[i + 1] z) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨i, by omega, rfl, rfl⟩)
    exact Relation.EqvGen.trans _ _ _ (ih (by omega)) hstep

private lemma iterate_dist {α : Type} {d : ℕ} {f : α → EuclideanSpace ℝ (Fin d)}
    {b : α → α} (hb : ∀ x y, dist (f (b x)) (f (b y)) = dist (f x) (f y)) :
    ∀ (s : ℕ) (x y : α), dist (f (b^[s] x)) (f (b^[s] y)) = dist (f x) (f y) := by
  intro s
  induction s with
  | zero => intro x y; rfl
  | succ s ih =>
    intro x y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hb, ih]

private lemma iterate_E {α : Type} {E : α → α → Prop} {b : α → α}
    (hb : ∀ x y, E x y → E (b x) (b y)) :
    ∀ (s : ℕ) {x y : α}, E x y → E (b^[s] x) (b^[s] y) := by
  intro s
  induction s with
  | zero => intro x y h; exact h
  | succ s ih =>
    intro x y h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hb _ _ (ih h)

private lemma kriz_step {α : Type} [Fintype α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)} {E : α → α → Prop}
    (hE : Equivalence E) (hf : IsFinERamsey f E)
    (b : α → α)
    (hb_dist : ∀ x y, dist (f (b x)) (f (b y)) = dist (f x) (f y))
    (hb_E : ∀ x y, E x y → E (b x) (b y))
    (z : α) (t : ℕ) (ht : 1 ≤ t) (hbt : b^[t] z = z) :
    ∀ n : ℕ, IsFinERamsey f (krizRel E b z n) := by
  classical
  intro n
  induction n with
  | zero =>
    refine isFinERamsey_mono hf fun x y hxy => ?_
    induction hxy with
    | rel a c hac =>
      rcases hac with h | ⟨i, hi, _⟩
      · exact h
      · omega
    | refl a => exact hE.refl a
    | symm a c _ ih => exact hE.symm ih
    | trans a c e _ _ ih1 ih2 => exact hE.trans ih1 ih2
  | succ n ih =>
    by_cases ht1 : t = 1
    · subst ht1
      have hbz : b z = z := by simpa using hbt
      have hbit : ∀ i : ℕ, b^[i] z = z := by
        intro i
        induction i with
        | zero => rfl
        | succ i ihi => rw [Function.iterate_succ_apply', ihi, hbz]
      refine isFinERamsey_mono ih fun x y hxy => ?_
      induction hxy with
      | rel a c hac =>
        rcases hac with h | ⟨i, _, rfl, rfl⟩
        · exact krizRel_of_E h
        · rw [hbit i, hbit (i + 1)]
          exact Relation.EqvGen.refl z
      | refl a => exact Relation.EqvGen.refl a
      | symm a c _ iha => exact Relation.EqvGen.symm _ _ iha
      | trans a c e _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · have ht2 : 2 ≤ t := by omega
      intro k hk
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      let c_hyp : ℕ := Fintype.card (Fin (n + 1) → Fin k)
      have hc_hyp : 0 < c_hyp := Fintype.card_pos
      let eHyp : (Fin (n + 1) → Fin k) ≃ Fin c_hyp := Fintype.equivFin _
      obtain ⟨m, hm⟩ := hypergraph_ramsey (t - 1) c_hyp t hc_hyp
      have hpow := isFinERamsey_pow ih m
      let sc : ℝ := (Real.sqrt (t : ℝ))⁻¹
      have hpow_sc := isFinERamsey_smul hpow (r := sc)
      obtain ⟨N, S, hS⟩ := hpow_sc k hk
      refine ⟨N, S, fun c => ?_⟩
      obtain ⟨ψ, hψS, hψDist, hψCol⟩ := hS c
      -- For each (t - 1)-subset P of Fin m and i : Fin (n + 1), define u_i(P) : Fin m → α
      let u : ∀ (P : Finset (Fin m)), P.card = t - 1 → Fin (n + 1) → (Fin m → α) :=
        fun P hP i r =>
          if hr : r ∈ P then
            b^[i.1 + ((P.orderIsoOfFin hP).symm ⟨r, hr⟩).1 + 1] z
          else
            b^[i.1] z
      let τ : {P : Finset (Fin m) // P.card = t - 1} → Fin c_hyp := fun ⟨P, hP⟩ =>
        eHyp (fun i => c (ψ (u P hP i)))
      obtain ⟨M, col, hMcard, hMmono⟩ := hm τ
      let eM : Fin t ≃o M := M.orderIsoOfFin hMcard
      -- Define φbar : α → (Fin m → α)
      let φbar : α → (Fin m → α) := fun x r =>
        if hr : r ∈ M then b^[(eM.symm ⟨r, hr⟩).1] x else z
      refine ⟨fun x => ψ (φbar x), fun x => hψS (φbar x), ?_, ?_⟩
      · -- Distance preservation
        intro x y
        rw [hψDist (φbar x) (φbar y), dist_smul₀, dist_powVec]
        have hsum : (∑ r : Fin m, dist (f (φbar x r)) (f (φbar y r)) ^ 2) =
            (t : ℝ) * dist (f x) (f y) ^ 2 := by
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun r => r ∈ M) (f := fun r => dist (f (φbar x r)) (f (φbar y r)) ^ 2)
          have hnot : (∑ r ∈ Finset.univ.filter (fun r => ¬ r ∈ M),
              dist (f (φbar x r)) (f (φbar y r)) ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hr' : r ∉ M := (Finset.mem_filter.mp hr).2
            simp [φbar, hr']
          have hmem : (∑ r ∈ Finset.univ.filter (fun r => r ∈ M),
              dist (f (φbar x r)) (f (φbar y r)) ^ 2) =
              ∑ r ∈ M, dist (f x) (f y) ^ 2 := by
            have hfilt : Finset.univ.filter (fun r => r ∈ M) = M := by
              ext r; simp
            rw [hfilt]
            refine Finset.sum_congr rfl fun r hr => ?_
            simp only [φbar, hr, dite_true]
            rw [iterate_dist hb_dist]
          rw [← hsplit, hnot, add_zero, hmem, Finset.sum_const, hMcard, nsmul_eq_mul]
        rw [hsum, Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_sq dist_nonneg]
        have htpos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
        dsimp only [sc]
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt htpos), one_mul]
      · -- Color equivalence for krizRel E b z (n + 1)
        have hE_col : ∀ x y, E x y → c (ψ (φbar x)) = c (ψ (φbar y)) := by
          intro x y hxy
          refine hψCol (φbar x) (φbar y) fun r => ?_
          by_cases hr : r ∈ M
          · simp only [φbar, hr, dite_true]
            exact krizRel_of_E (iterate_E hb_E _ hxy)
          · simp only [φbar, hr, dite_false]
            exact Relation.EqvGen.refl z
        have hstep_col : ∀ i : Fin (n + 1),
            c (ψ (φbar (b^[i.1] z))) = c (ψ (φbar (b^[i.1 + 1] z))) := by
          intro i
          let q0 : Fin m := (eM ⟨0, by omega⟩).1
          let qlast : Fin m := (eM ⟨t - 1, by omega⟩).1
          have hq0M : q0 ∈ M := (eM ⟨0, by omega⟩).2
          have hqlastM : qlast ∈ M := (eM ⟨t - 1, by omega⟩).2
          let P1 : Finset (Fin m) := M.erase q0
          let P2 : Finset (Fin m) := M.erase qlast
          have hP1card : P1.card = t - 1 := by
            rw [Finset.card_erase_of_mem hq0M, hMcard]
          have hP2card : P2.card = t - 1 := by
            rw [Finset.card_erase_of_mem hqlastM, hMcard]
          -- Helper: compute index in P1 and P2 via orderIsoOfFin
          have hP1_idx : ∀ (s : Fin t) (hs : 1 ≤ s.1),
              ((P1.orderIsoOfFin hP1card).symm ⟨(eM s).1,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := eM.injective (Subtype.ext h)
                  have : s.1 = 0 := congrArg Fin.val this
                  omega, (eM s).2⟩⟩).1 = s.1 - 1 := by
            intro s hs
            let idxP1 : Fin (t - 1) := ⟨s.1 - 1, by omega⟩
            suffices h : (P1.orderIsoOfFin hP1card) idxP1 = ⟨(eM s).1,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := eM.injective (Subtype.ext h)
                  have : s.1 = 0 := congrArg Fin.val this
                  omega, (eM s).2⟩⟩ by
              have := congrArg (P1.orderIsoOfFin hP1card).symm h
              rw [OrderIso.symm_apply_apply] at this
              exact congrArg Fin.val this.symm
            -- Build the explicit order iso Fin (t - 1) ≃o P1 and use uniqueness
            let iso1 : Fin (t - 1) ≃o P1 :=
              { toFun := fun j => ⟨(eM ⟨j.1 + 1, by omega⟩).1,
                  Finset.mem_erase.mpr ⟨fun h => by
                    have := eM.injective (Subtype.ext h)
                    have : j.1 + 1 = 0 := congrArg Fin.val this
                    omega, (eM ⟨j.1 + 1, by omega⟩).2⟩⟩
                invFun := fun x =>
                  have hxM : x.1 ∈ M := Finset.mem_of_mem_erase x.2
                  have hxne : x.1 ≠ q0 := Finset.ne_of_mem_erase x.2
                  have hlt : (eM.symm ⟨x.1, hxM⟩).1 < t := (eM.symm ⟨x.1, hxM⟩).2
                  have hpos : 0 < (eM.symm ⟨x.1, hxM⟩).1 := by
                    by_contra h0
                    have h0' : (eM.symm ⟨x.1, hxM⟩) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                    have := congrArg (fun a => (eM a).1) h0'
                    simp at this
                    exact hxne this
                  ⟨(eM.symm ⟨x.1, hxM⟩).1 - 1, by omega⟩
                left_inv := fun j => by
                  ext
                  simp
                right_inv := fun x => by
                  ext
                  have hxM : x.1 ∈ M := Finset.mem_of_mem_erase x.2
                  have hxne : x.1 ≠ q0 := Finset.ne_of_mem_erase x.2
                  have hlt : (eM.symm ⟨x.1, hxM⟩).1 < t := (eM.symm ⟨x.1, hxM⟩).2
                  have hpos : 0 < (eM.symm ⟨x.1, hxM⟩).1 := by
                    by_contra h0
                    have h0' : (eM.symm ⟨x.1, hxM⟩) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                    have := congrArg (fun a => (eM a).1) h0'
                    simp at this
                    exact hxne this
                  have hfeq : (⟨(eM.symm ⟨x.1, hxM⟩).1 - 1 + 1, by omega⟩ : Fin t) =
                      eM.symm ⟨x.1, hxM⟩ := Fin.ext (by dsimp; omega)
                  simp [hfeq]
                map_rel_iff' := by
                  intro j₁ j₂
                  change (eM ⟨j₁.1 + 1, by omega⟩).1 ≤ (eM ⟨j₂.1 + 1, by omega⟩).1 ↔ j₁ ≤ j₂
                  have h1 : (eM ⟨j₁.1 + 1, by omega⟩) ≤ (eM ⟨j₂.1 + 1, by omega⟩) ↔
                      (⟨j₁.1 + 1, by omega⟩ : Fin t) ≤ ⟨j₂.1 + 1, by omega⟩ := eM.map_rel_iff
                  exact h1.trans ⟨fun h => Fin.le_def.mpr (by have := Fin.le_def.mp h; simp at this; omega),
                    fun h => Fin.le_def.mpr (by have := Fin.le_def.mp h; simp; omega)⟩ }
            have hiso_eq : P1.orderIsoOfFin hP1card = iso1 :=
              Subsingleton.elim _ _
            rw [hiso_eq]
            ext
            have hseq : (⟨s.1 - 1 + 1, by have := s.2; omega⟩ : Fin t) = s := Fin.ext (by dsimp; omega)
            simp [iso1, idxP1, hseq]
          have hP2_idx : ∀ (s : Fin t) (hs : s.1 < t - 1),
              ((P2.orderIsoOfFin hP2card).symm ⟨(eM s).1,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := eM.injective (Subtype.ext h)
                  have : s.1 = t - 1 := congrArg Fin.val this
                  omega, (eM s).2⟩⟩).1 = s.1 := by
            intro s hs
            let idxP2 : Fin (t - 1) := ⟨s.1, hs⟩
            suffices h : (P2.orderIsoOfFin hP2card) idxP2 = ⟨(eM s).1,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := eM.injective (Subtype.ext h)
                  have : s.1 = t - 1 := congrArg Fin.val this
                  omega, (eM s).2⟩⟩ by
              have := congrArg (P2.orderIsoOfFin hP2card).symm h
              rw [OrderIso.symm_apply_apply] at this
              exact congrArg Fin.val this.symm
            let iso2 : Fin (t - 1) ≃o P2 :=
              { toFun := fun j => ⟨(eM ⟨j.1, by omega⟩).1,
                  Finset.mem_erase.mpr ⟨fun h => by
                    have := eM.injective (Subtype.ext h)
                    have : j.1 = t - 1 := congrArg Fin.val this
                    omega, (eM ⟨j.1, by omega⟩).2⟩⟩
                invFun := fun x =>
                  have hxM : x.1 ∈ M := Finset.mem_of_mem_erase x.2
                  have hxne : x.1 ≠ qlast := Finset.ne_of_mem_erase x.2
                  have hlt : (eM.symm ⟨x.1, hxM⟩).1 < t - 1 := by
                    by_contra hge
                    have hlt' := (eM.symm ⟨x.1, hxM⟩).2
                    have heq' : (eM.symm ⟨x.1, hxM⟩) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have := congrArg (fun a => (eM a).1) heq'
                    simp at this
                    exact hxne this
                  ⟨(eM.symm ⟨x.1, hxM⟩).1, hlt⟩
                left_inv := fun j => by ext; simp
                right_inv := fun x => by
                  ext
                  have hxM : x.1 ∈ M := Finset.mem_of_mem_erase x.2
                  have hfeq : (⟨(eM.symm ⟨x.1, hxM⟩).1, (eM.symm ⟨x.1, hxM⟩).2⟩ : Fin t) =
                      eM.symm ⟨x.1, hxM⟩ := Fin.ext rfl
                  simp [hfeq]
                map_rel_iff' := by
                  intro j₁ j₂
                  change (eM ⟨j₁.1, by omega⟩).1 ≤ (eM ⟨j₂.1, by omega⟩).1 ↔ j₁ ≤ j₂
                  have h1 : (eM ⟨j₁.1, by omega⟩) ≤ (eM ⟨j₂.1, by omega⟩) ↔
                      (⟨j₁.1, by omega⟩ : Fin t) ≤ ⟨j₂.1, by omega⟩ := eM.map_rel_iff
                  exact h1.trans ⟨fun h => Fin.le_def.mpr h, fun h => Fin.le_def.mpr h⟩ }
            have hiso_eq : P2.orderIsoOfFin hP2card = iso2 :=
              Subsingleton.elim _ _
            rw [hiso_eq]
            ext
            simp [iso2, idxP2]
          -- Step A: c (ψ (φbar (b^[i] z))) = c (ψ (u P1 hP1card i))
          have hA : c (ψ (φbar (b^[i.1] z))) = c (ψ (u P1 hP1card i)) := by
            refine hψCol (φbar (b^[i.1] z)) (u P1 hP1card i) fun r => ?_
            by_cases hrM : r ∈ M
            · simp only [φbar, hrM, dite_true]
              let s := eM.symm ⟨r, hrM⟩
              have hrs : (eM s).1 = r := congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
              by_cases hs0 : s.1 = 0
              · have hrq0 : r = q0 := by
                  rw [← hrs]
                  have : s = ⟨0, by omega⟩ := Fin.ext hs0
                  rw [this]
                have hrP1 : r ∉ P1 := by rw [hrq0]; exact Finset.notMem_erase q0 M
                simp only [u, hrP1, dite_false]
                change krizRel E b z n (b^[s.1] (b^[i.1] z)) (b^[i.1] z)
                rw [hs0, Function.iterate_zero, id_eq]
                exact Relation.EqvGen.refl _
              · have hs1 : 1 ≤ s.1 := by omega
                have hrP1 : r ∈ P1 := by
                  refine Finset.mem_erase.mpr ⟨fun h => ?_, hrM⟩
                  have h1 : s = ⟨0, by omega⟩ := eM.injective (Subtype.ext (hrs.trans h))
                  exact hs0 (congrArg Fin.val h1)
                simp only [u, hrP1, dite_true]
                have hidx := hP1_idx s hs1
                have hsub : (⟨r, hrP1⟩ : P1) = ⟨(eM s).1,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have := eM.injective (Subtype.ext h)
                      have : s.1 = 0 := congrArg Fin.val this
                      omega, (eM s).2⟩⟩ := Subtype.ext hrs.symm
                rw [hsub, hidx, ← Function.iterate_add_apply]
                have hexp : s.1 + i.1 = i.1 + (s.1 - 1) + 1 := by omega
                rw [hexp]
                exact Relation.EqvGen.refl _
            · have hrP1 : r ∉ P1 := fun h => hrM (Finset.mem_of_mem_erase h)
              simp only [φbar, hrM, u, hrP1, dite_false]
              exact krizRel_iterate_le (by omega)
          -- Step B: c (ψ (u P1 hP1card i)) = c (ψ (u P2 hP2card i))
          have hB : c (ψ (u P1 hP1card i)) = c (ψ (u P2 hP2card i)) := by
            have h1 := hMmono P1 hP1card (Finset.erase_subset q0 M)
            have h2 := hMmono P2 hP2card (Finset.erase_subset qlast M)
            have h12 : τ ⟨P1, hP1card⟩ = τ ⟨P2, hP2card⟩ := h1.trans h2.symm
            exact congrFun (eHyp.injective h12) i
          -- Step C: c (ψ (u P2 hP2card i)) = c (ψ (φbar (b^[i + 1] z)))
          have hC : c (ψ (u P2 hP2card i)) = c (ψ (φbar (b^[i.1 + 1] z))) := by
            refine hψCol (u P2 hP2card i) (φbar (b^[i.1 + 1] z)) fun r => ?_
            by_cases hrM : r ∈ M
            · simp only [φbar, hrM, dite_true]
              let s := eM.symm ⟨r, hrM⟩
              have hrs : (eM s).1 = r := congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
              by_cases hslast : s.1 = t - 1
              · have hrql : r = qlast := by
                  rw [← hrs]
                  have : s = ⟨t - 1, by omega⟩ := Fin.ext hslast
                  rw [this]
                have hrP2 : r ∉ P2 := by rw [hrql]; exact Finset.notMem_erase qlast M
                simp only [u, hrP2, dite_false]
                change krizRel E b z n (b^[i.1] z) (b^[s.1] (b^[i.1 + 1] z))
                rw [hslast, ← Function.iterate_add_apply]
                have hexp : t - 1 + (i.1 + 1) = i.1 + t := by omega
                rw [hexp, Function.iterate_add_apply, hbt]
                exact Relation.EqvGen.refl _
              · have hslt : s.1 < t - 1 := by have := s.2; omega
                have hrP2 : r ∈ P2 := by
                  refine Finset.mem_erase.mpr ⟨fun h => ?_, hrM⟩
                  have h1 : s = ⟨t - 1, by omega⟩ := eM.injective (Subtype.ext (hrs.trans h))
                  exact hslast (congrArg Fin.val h1)
                simp only [u, hrP2, dite_true]
                have hidx := hP2_idx s hslt
                have hsub : (⟨r, hrP2⟩ : P2) = ⟨(eM s).1,
                    Finset.mem_erase.mpr ⟨fun h => by
                      have := eM.injective (Subtype.ext h)
                      have : s.1 = t - 1 := congrArg Fin.val this
                      omega, (eM s).2⟩⟩ := Subtype.ext hrs.symm
                rw [hsub, hidx, ← Function.iterate_add_apply]
                have hexp : s.1 + (i.1 + 1) = i.1 + s.1 + 1 := by omega
                rw [hexp]
                exact Relation.EqvGen.refl _
            · have hrP2 : r ∉ P2 := fun h => hrM (Finset.mem_of_mem_erase h)
              simp only [φbar, hrM, u, hrP2, dite_false]
              exact Relation.EqvGen.symm _ _ (krizRel_iterate_le (by omega))
          exact hA.trans (hB.trans hC)
        intro x y hxy
        induction hxy with
        | rel a c hac =>
          rcases hac with h | ⟨i, hi, rfl, rfl⟩
          · exact hE_col a c h
          · exact hstep_col ⟨i, hi⟩
        | refl a => rfl
        | symm a c _ iha => exact iha.symm
        | trans a c e _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Step 3: Two-Point Configurations and Dihedral Orbits `D_{2k}` Are Ramsey -/

private noncomputable def twoPointMap (z : ℝ) : Bool → EuclideanSpace ℝ (Fin 1)
  | false => !₂[-z]
  | true => !₂[z]

private lemma isFinERamsey_twoPoint (z : ℝ) :
    IsFinERamsey (twoPointMap z) (fun _ _ => True) := by
  have hb_dist : ∀ x y : Bool,
      dist (twoPointMap z (!x)) (twoPointMap z (!y)) =
        dist (twoPointMap z x) (twoPointMap z y) := by
    intro x y
    cases x <;> cases y <;> simp [twoPointMap, EuclideanSpace.dist_eq, Real.dist_eq] <;>
      (congr 1; ring)
  have hstep := kriz_step eq_equivalence (isFinERamsey_eq (twoPointMap z))
    Bool.not hb_dist (fun _ _ h => h ▸ rfl) false 2 (by omega) rfl 1
  refine isFinERamsey_mono hstep fun x y _ => ?_
  have hft : krizRel Eq Bool.not false 1 false true :=
    Relation.EqvGen.rel false true (Or.inr ⟨0, by omega, rfl, rfl⟩)
  cases x <;> cases y
  · exact Relation.EqvGen.refl false
  · exact hft
  · exact Relation.EqvGen.symm _ _ hft
  · exact Relation.EqvGen.refl true

private noncomputable def yMap (R φ : ℝ) (k : ℕ) : Bool × Fin k → EuclideanSpace ℝ (Fin 2)
  | (false, j) =>
      !₂[R * Real.cos (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)),
         R * Real.sin (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))]
  | (true, j) =>
      !₂[-(R * Real.cos (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))),
         R * Real.sin (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))]

private lemma dist_rot2d (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (!₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1])
         (!₂[Real.cos θ * y 0 - Real.sin θ * y 1, Real.sin θ * y 0 + Real.cos θ * y 1]) =
      dist x y := by
  have hsq :
      dist (!₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1])
           (!₂[Real.cos θ * y 0 - Real.sin θ * y 1, Real.sin θ * y 0 + Real.cos θ * y 1]) ^ 2 =
        dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have h1 : 0 ≤ dist (!₂[Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1])
      (!₂[Real.cos θ * y 0 - Real.sin θ * y 1, Real.sin θ * y 0 + Real.cos θ * y 1]) :=
    dist_nonneg
  have h2 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma isFinERamsey_yMap (R φ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    IsFinERamsey (yMap R φ k) (fun _ _ => True) := by
  have hkpos : 0 < k := hk
  let b1 : Bool × Fin k → Bool × Fin k
    | (false, j) => (false, ⟨(j.1 + 1) % k, Nat.mod_lt _ hkpos⟩)
    | (true, j) => (true, ⟨(j.1 + k - 1) % k, Nat.mod_lt _ hkpos⟩)
  let θ : ℝ := 2 * Real.pi / (k : ℝ)
  have hb1_rot : ∀ p : Bool × Fin k,
      yMap R φ k (b1 p) =
        !₂[Real.cos θ * (yMap R φ k p 0) - Real.sin θ * (yMap R φ k p 1),
           Real.sin θ * (yMap R φ k p 0) + Real.cos θ * (yMap R φ k p 1)] := by
    intro ⟨w, j⟩
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    cases w with
    | false =>
      have hmod : (((j.1 + 1) % k : ℕ) : ℝ) =
          if j.1 + 1 < k then (j.1 : ℝ) + 1 else (j.1 : ℝ) + 1 - (k : ℝ) := by
        split_ifs with hlt
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
        · have heq : j.1 + 1 = k := by omega
          have heqR : (j.1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast heq
          rw [heq, Nat.mod_self]; push_cast; linarith
      ext idx
      fin_cases idx <;> simp only [yMap, b1, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hmod]
      · split_ifs
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) + 1) / (k : ℝ) =
              (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) + θ := by dsimp [θ]; field_simp; ring
          rw [hang, Real.cos_add]; ring
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) + 1 - (k : ℝ)) / (k : ℝ) =
              ((φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) + θ) - 2 * Real.pi := by
            dsimp [θ]; field_simp; ring
          rw [hang, Real.cos_sub_two_pi, Real.cos_add]; ring
      · split_ifs
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) + 1) / (k : ℝ) =
              (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) + θ := by dsimp [θ]; field_simp; ring
          rw [hang, Real.sin_add]; ring
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) + 1 - (k : ℝ)) / (k : ℝ) =
              ((φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) + θ) - 2 * Real.pi := by
            dsimp [θ]; field_simp; ring
          rw [hang, Real.sin_sub_two_pi, Real.sin_add]; ring
    | true =>
      have hmod : (((j.1 + k - 1) % k : ℕ) : ℝ) =
          if j.1 = 0 then (k : ℝ) - 1 else (j.1 : ℝ) - 1 := by
        split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.cast_sub hk]; simp
        · have h1 : j.1 + k - 1 = (j.1 - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]
          simp
      ext idx
      fin_cases idx <;> simp only [yMap, b1, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hmod]
      · split_ifs
        · have hang : φ + 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) =
              ((φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) - θ) + 2 * Real.pi := by
            have hj0 : (j.1 : ℝ) = 0 := by exact_mod_cast ‹j.1 = 0›
            rw [hj0]; dsimp [θ]; field_simp; ring
          rw [hang, Real.cos_add_two_pi, Real.cos_sub]; ring
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) - 1) / (k : ℝ) =
              (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) - θ := by
            dsimp [θ]; field_simp; ring
          rw [hang, Real.cos_sub]; ring
      · split_ifs
        · have hang : φ + 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) =
              ((φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) - θ) + 2 * Real.pi := by
            have hj0 : (j.1 : ℝ) = 0 := by exact_mod_cast ‹j.1 = 0›
            rw [hj0]; dsimp [θ]; field_simp; ring
          rw [hang, Real.sin_add_two_pi, Real.sin_sub]; ring
        · have hang : φ + 2 * Real.pi * ((j.1 : ℝ) - 1) / (k : ℝ) =
              (φ + 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) - θ := by
            dsimp [θ]; field_simp; ring
          rw [hang, Real.sin_sub]; ring
  have hb1_dist : ∀ p q, dist (yMap R φ k (b1 p)) (yMap R φ k (b1 q)) =
      dist (yMap R φ k p) (yMap R φ k q) := by
    intro p q
    rw [hb1_rot p, hb1_rot q, dist_rot2d]
  have hb1_false_iter : ∀ (n : ℕ) (j : Fin k),
      b1^[n] (false, j) = (false, ⟨(j.1 + n) % k, Nat.mod_lt _ hkpos⟩) := by
    intro n
    induction n with
    | zero =>
      intro j
      simp [Nat.mod_eq_of_lt j.2]
    | succ n ih =>
      intro j
      rw [Function.iterate_succ_apply', ih]
      simp only [b1, Prod.mk.injEq, true_and]
      ext
      change ((j.1 + n) % k + 1) % k = (j.1 + (n + 1)) % k
      rw [Nat.mod_add_mod, add_assoc]
  have hb1_true_iter : ∀ (n : ℕ) (j : Fin k),
      b1^[n] (true, j) = (true, ⟨(j.1 + n * (k - 1)) % k, Nat.mod_lt _ hkpos⟩) := by
    intro n
    induction n with
    | zero =>
      intro j
      simp [Nat.mod_eq_of_lt j.2]
    | succ n ih =>
      intro j
      rw [Function.iterate_succ_apply', ih]
      simp only [b1, Prod.mk.injEq, true_and]
      ext
      change ((j.1 + n * (k - 1)) % k + k - 1) % k = (j.1 + (n + 1) * (k - 1)) % k
      have h1 : (j.1 + n * (k - 1)) % k + k - 1 = (j.1 + n * (k - 1)) % k + (k - 1) := by omega
      rw [h1, Nat.mod_add_mod]
      congr 1
      have : (n + 1) * (k - 1) = n * (k - 1) + (k - 1) := by ring
      omega
  -- Step 3.1: Merge the `false` orbit
  let z0 : Bool × Fin k := (false, ⟨0, hkpos⟩)
  have hb1_z0 : b1^[k] z0 = z0 := by
    rw [hb1_false_iter]
    simp [z0]
  have h1 := kriz_step eq_equivalence (isFinERamsey_eq (yMap R φ k))
    b1 hb1_dist (fun _ _ h => h ▸ rfl) z0 k hk hb1_z0 k
  -- Weaken krizRel Eq b1 z0 k to E1 (where all (false, _) are equivalent, (true, j) only to self)
  let E1 : (Bool × Fin k) → (Bool × Fin k) → Prop :=
    fun p q => (p.1 = false ∧ q.1 = false) ∨ p = q
  have hE1_equiv : Equivalence E1 :=
    { refl := fun p => Or.inr rfl
      symm := fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun h => Or.inr h.symm)
      trans := fun h1 h2 => by
        rcases h1 with ⟨ha, hb⟩ | rfl
        · rcases h2 with ⟨_, hc⟩ | rfl
          · exact Or.inl ⟨ha, hc⟩
          · exact Or.inl ⟨ha, hb⟩
        · exact h2 }
  have hE1_ram : IsFinERamsey (yMap R φ k) E1 := by
    refine isFinERamsey_mono h1 fun p q hpq => ?_
    rcases hpq with ⟨hp, hq⟩ | rfl
    · have hp' : krizRel Eq b1 z0 k z0 p := by
        rcases p with ⟨w, j⟩
        simp only at hp; subst hp
        have hEq : b1^[j.1] z0 = (false, j) := by
          rw [hb1_false_iter]; ext <;> simp [Nat.mod_eq_of_lt j.2]
        rw [← hEq]
        exact krizRel_iterate_le (by omega)
      have hq' : krizRel Eq b1 z0 k z0 q := by
        rcases q with ⟨w, j⟩
        simp only at hq; subst hq
        have hEq : b1^[j.1] z0 = (false, j) := by
          rw [hb1_false_iter]; ext <;> simp [Nat.mod_eq_of_lt j.2]
        rw [← hEq]
        exact krizRel_iterate_le (by omega)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hp') hq'
    · exact Relation.EqvGen.refl p
  -- Step 3.2: Merge the `true` orbit
  let z1 : Bool × Fin k := (true, ⟨0, hkpos⟩)
  have hb1_z1 : b1^[k] z1 = z1 := by
    rw [hb1_true_iter]
    simp only [z1, zero_add, Nat.mul_mod_right]
  have hb1_E1 : ∀ p q, E1 p q → E1 (b1 p) (b1 q) := by
    intro p q hpq
    rcases hpq with ⟨hp, hq⟩ | rfl
    · rcases p with ⟨w1, j1⟩; rcases q with ⟨w2, j2⟩
      simp only at hp hq; subst hp; subst hq
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr rfl
  have h2 := kriz_step hE1_equiv hE1_ram b1 hb1_dist hb1_E1 z1 k hk hb1_z1 k
  -- Weaken to E2: p.1 = q.1
  let E2 : (Bool × Fin k) → (Bool × Fin k) → Prop := fun p q => p.1 = q.1
  have hE2_equiv : Equivalence E2 :=
    { refl := fun _ => rfl, symm := fun h => h.symm, trans := fun h1 h2 => h1.trans h2 }
  have hE2_ram : IsFinERamsey (yMap R φ k) E2 := by
    refine isFinERamsey_mono h2 fun p q hpq => ?_
    rcases p with ⟨w1, j1⟩; rcases q with ⟨w2, j2⟩
    simp only [E2] at hpq; subst hpq
    cases w1 with
    | false => exact krizRel_of_E (Or.inl ⟨rfl, rfl⟩)
    | true =>
      have hreach : ∀ j : Fin k, krizRel E1 b1 z1 k z1 (true, j) := by
        intro j
        by_cases hj0 : j.1 = 0
        · have : (true, j) = z1 := by ext; rfl; exact hj0
          rw [this]; exact Relation.EqvGen.refl z1
        · let n : ℕ := k - j.1
          have hn : n ≤ k := by omega
          have hEq : b1^[n] z1 = (true, j) := by
            rw [hb1_true_iter]
            simp only [zero_add, Prod.mk.injEq, true_and]
            ext
            change (n * (k - 1)) % k = j.1
            have hn1 : 1 ≤ n := by have := j.2; omega
            have h1 : n * (k - 1) + n = n * k := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
            have h2 : (n - 1) * k + k = n * k := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hn1]
            have hmul : n * (k - 1) = (n - 1) * k + j.1 := by omega
            rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
          rw [← hEq]
          exact krizRel_iterate_le hn
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hreach j1)) (hreach j2)
  -- Step 3.3: Merge `false` and `true` via reflection b2
  let b2 : Bool × Fin k → Bool × Fin k := fun ⟨w, j⟩ => (!w, j)
  have hb2_dist : ∀ p q, dist (yMap R φ k (b2 p)) (yMap R φ k (b2 q)) =
      dist (yMap R φ k p) (yMap R φ k q) := by
    intro p q
    have hsq : dist (yMap R φ k (b2 p)) (yMap R φ k (b2 q)) ^ 2 =
        dist (yMap R φ k p) (yMap R φ k q) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases p with ⟨w1, j1⟩; rcases q with ⟨w2, j2⟩
      cases w1 <;> cases w2 <;>
        simp [yMap, b2, Real.dist_eq, sq_abs] <;> ring
    have h1 : 0 ≤ dist (yMap R φ k (b2 p)) (yMap R φ k (b2 q)) := dist_nonneg
    have h2 : 0 ≤ dist (yMap R φ k p) (yMap R φ k q) := dist_nonneg
    nlinarith
  have hb2_E2 : ∀ p q, E2 p q → E2 (b2 p) (b2 q) := by
    intro ⟨w1, j1⟩ ⟨w2, j2⟩ h
    simp only [E2] at h; simp [E2, b2, h]
  have hb2_z0 : b2^[2] z0 = z0 := by simp [b2, z0]
  have h3 := kriz_step hE2_equiv hE2_ram b2 hb2_dist hb2_E2 z0 2 (by omega) hb2_z0 1
  refine isFinERamsey_mono h3 fun p q _ => ?_
  have hz01 : krizRel E2 b2 z0 1 z0 z1 :=
    Relation.EqvGen.rel z0 z1 (Or.inr ⟨0, by omega, rfl, rfl⟩)
  have hreach : ∀ r : Bool × Fin k, krizRel E2 b2 z0 1 z0 r := by
    intro ⟨w, j⟩
    cases w with
    | false => exact krizRel_of_E rfl
    | true => exact Relation.EqvGen.trans _ _ _ hz01 (krizRel_of_E rfl)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hreach p)) (hreach q)

/-! ### Step 4: Isosceles Trapezoid Embedding & Main Theorem -/

private lemma isRamsey_of_isFinERamsey_embed {α : Type} [Fintype α] {d : ℕ}
    {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : IsFinERamsey f (fun _ _ => True))
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hAfin : A.Finite) (hAne : A.Nonempty)
    (ι : A → α) (hdist : ∀ a₁ a₂ : A, dist (f (ι a₁)) (f (ι a₂)) = dist (a₁ : EuclideanSpace ℝ (Fin 2)) (a₂ : EuclideanSpace ℝ (Fin 2))) :
    IsRamsey A := by
  refine ⟨hAfin, fun k hk => ?_⟩
  obtain ⟨N, _, hS⟩ := hf k hk
  refine ⟨N, fun c => ?_⟩
  obtain ⟨p, _, hpDist, hpCol⟩ := hS c
  obtain ⟨a₀, ha₀⟩ := hAne
  refine ⟨fun a => p (ι a), ?_, c (p (ι ⟨a₀, ha₀⟩)), fun a => hpCol (ι a) (ι ⟨a₀, ha₀⟩) trivial⟩
  intro a₁ a₂
  rw [edist_dist, edist_dist, hpDist (ι a₁) (ι a₂), hdist a₁ a₂]

private lemma cos_eq_cos_circle (R φ θ₁ α : ℝ)
    (hcos : Real.cos (θ₁ - φ) = Real.cos α) :
    (R * Real.cos θ₁ = R * Real.cos (φ + α) ∧ R * Real.sin θ₁ = R * Real.sin (φ + α)) ∨
    (R * Real.cos θ₁ = R * Real.cos (φ - α) ∧ R * Real.sin θ₁ = R * Real.sin (φ - α)) := by
  have hsin_sq : Real.sin (θ₁ - φ) ^ 2 = Real.sin α ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (θ₁ - φ)
    have h2 := Real.sin_sq_add_cos_sq α
    rw [hcos] at h1
    linarith
  have hsin : Real.sin (θ₁ - φ) = Real.sin α ∨ Real.sin (θ₁ - φ) = -Real.sin α :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq
  have hθ : θ₁ = φ + (θ₁ - φ) := by ring
  rcases hsin with hpos | hneg
  · left
    constructor
    · rw [hθ, Real.cos_add, Real.cos_add, hcos, hpos]
    · rw [hθ, Real.sin_add, Real.sin_add, hcos, hpos]
  · right
    constructor
    · rw [hθ, Real.cos_add, hcos, hneg, Real.cos_sub]; ring
    · rw [hθ, Real.sin_add, hcos, hneg, Real.sin_sub]; ring

private lemma polar_of_norm_eq (x y R : ℝ) (hR : 0 < R) (hxy : x ^ 2 + y ^ 2 = R ^ 2) :
    ∃ φ : ℝ, x = R * Real.cos φ ∧ y = R * Real.sin φ := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = R := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (x ^ 2 + y ^ 2) = R
    rw [hxy, Real.sqrt_sq (le_of_lt hR)]
  refine ⟨z.arg, ?_, ?_⟩
  · have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz_norm; linarith)
    change Real.cos z.arg = x / ‖z‖ at this
    rw [this, hz_norm, mul_div_cancel₀ _ (ne_of_gt hR)]
  · have := Complex.sin_arg z
    change Real.sin z.arg = y / ‖z‖ at this
    rw [this, hz_norm, mul_div_cancel₀ _ (ne_of_gt hR)]

private lemma exists_tilt_angle (s' t' h' : ℝ) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (hh' : 0 < h') (hne : s' ≠ t') :
    ∃ (k : ℕ) (u : ℝ), 3 ≤ k ∧ 0 < u ∧ u < h' ∧
      let y0 := (t' ^ 2 - s' ^ 2 + u ^ 2) / (2 * u)
      let R := Real.sqrt (s' ^ 2 + y0 ^ 2)
      let L := Real.sqrt ((s' - t') ^ 2 + u ^ 2)
      0 < R ∧ L = 2 * R * Real.sin (Real.pi / (k : ℝ)) := by
  let y0 : ℝ → ℝ := fun u => (t' ^ 2 - s' ^ 2 + u ^ 2) / (2 * u)
  let R : ℝ → ℝ := fun u => Real.sqrt (s' ^ 2 + y0 u ^ 2)
  let L : ℝ → ℝ := fun u => Real.sqrt ((s' - t') ^ 2 + u ^ 2)
  let g : ℝ → ℝ := fun u => L u / (2 * R u)
  have hR_pos : ∀ u, 0 < u → 0 < R u := by
    intro u hu
    refine Real.sqrt_pos.mpr ?_
    by_cases hs0 : s' = 0
    · have htpos : 0 < t' := lt_of_le_of_ne ht' (fun h => hne (hs0.trans h))
      have hy : 0 < y0 u := by
        dsimp [y0]; rw [hs0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        positivity
      positivity
    · have hspos : 0 < s' := lt_of_le_of_ne hs' (Ne.symm hs0)
      have hs2 : 0 < s' ^ 2 := by positivity
      linarith [sq_nonneg (y0 u)]
  have hL_pos : ∀ u, 0 < u → 0 < L u := fun u hu => Real.sqrt_pos.mpr (by positivity)
  have hg_h'_pos : 0 < g h' := by
    dsimp [g]
    exact div_pos (hL_pos h' hh') (mul_pos two_pos (hR_pos h' hh'))
  -- Pick k ≥ 3 with π / k < g h'
  obtain ⟨k0, hk0⟩ := exists_nat_gt (Real.pi / g h')
  let k : ℕ := max 3 k0
  have hk3 : 3 ≤ k := le_max_left 3 k0
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpi_k_lt : Real.pi / (k : ℝ) < g h' := by
    have hk0_le : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 k0
    have hgt : Real.pi / g h' < (k : ℝ) := lt_of_lt_of_le hk0 hk0_le
    rw [div_lt_iff₀ hkR_pos]
    rw [div_lt_iff₀ hg_h'_pos] at hgt
    linarith
  have hsin_lt : Real.sin (Real.pi / (k : ℝ)) < g h' :=
    lt_of_le_of_lt (Real.sin_le (by positivity)) hpi_k_lt
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have hk2 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    exact div_lt_self Real.pi_pos hk2
  -- Pick small u0 ∈ (0, h') with g u0 < sin(π / k)
  let D : ℝ := |t' ^ 2 - s' ^ 2|
  have hD_pos : 0 < D := by
    dsimp [D]
    rw [abs_pos]
    intro h0
    have hsq : t' ^ 2 = s' ^ 2 := by linarith
    have : t' = s' := by nlinarith
    exact hne this.symm
  let B : ℝ := |s' - t'| + h' + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let u0 : ℝ := min (h' / 2) (min (Real.sqrt (D / 2)) (Real.sin (Real.pi / (k : ℝ)) * (D / 2) / B))
  have hu0_pos : 0 < u0 := by
    dsimp [u0]
    refine lt_min (by linarith) (lt_min (Real.sqrt_pos.mpr (by linarith)) ?_)
    exact div_pos (mul_pos hsin_pos (by linarith)) hB_pos
  have hu0_le_half : u0 ≤ h' / 2 := min_le_left _ _
  have hu0_lt_h' : u0 < h' := by linarith
  have hu0_sq : u0 ^ 2 ≤ D / 2 := by
    have h1 : u0 ≤ Real.sqrt (D / 2) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc u0 ^ 2 ≤ Real.sqrt (D / 2) ^ 2 := by nlinarith
      _ = D / 2 := Real.sq_sqrt (by linarith)
  have hu0_bound : u0 ≤ Real.sin (Real.pi / (k : ℝ)) * (D / 2) / B :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hg_u0_lt : g u0 < Real.sin (Real.pi / (k : ℝ)) := by
    have hnum : D / 2 ≤ |t' ^ 2 - s' ^ 2 + u0 ^ 2| := by
      have htri : |t' ^ 2 - s' ^ 2| ≤ |t' ^ 2 - s' ^ 2 + u0 ^ 2| + u0 ^ 2 := by
        have h1 := abs_add_le (t' ^ 2 - s' ^ 2 + u0 ^ 2) (-u0 ^ 2)
        have h2 : (t' ^ 2 - s' ^ 2 + u0 ^ 2) + -u0 ^ 2 = t' ^ 2 - s' ^ 2 := by ring
        rw [h2, abs_neg, abs_of_nonneg (sq_nonneg u0)] at h1
        exact h1
      dsimp [D] at *
      linarith
    have h2R : (D / 2) / u0 ≤ 2 * R u0 := by
      have h1 : |y0 u0| ≤ R u0 := by
        dsimp [R]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s'])
      have h2 : 2 * |y0 u0| = |t' ^ 2 - s' ^ 2 + u0 ^ 2| / u0 := by
        dsimp [y0]
        rw [abs_div, abs_of_pos (mul_pos two_pos hu0_pos)]
        field_simp
      have h3 : (D / 2) / u0 ≤ |t' ^ 2 - s' ^ 2 + u0 ^ 2| / u0 :=
        div_le_div_of_nonneg_right hnum (le_of_lt hu0_pos)
      linarith
    have hL_lt : L u0 < B := by
      have h1 : L u0 ≤ |s' - t'| + u0 := by
        dsimp [L]
        have hsq : (s' - t') ^ 2 + u0 ^ 2 ≤ (|s' - t'| + u0) ^ 2 := by
          have : (|s' - t'| + u0) ^ 2 = (s' - t') ^ 2 + 2 * |s' - t'| * u0 + u0 ^ 2 := by
            rw [add_sq, sq_abs]
          nlinarith [abs_nonneg (s' - t')]
        calc Real.sqrt ((s' - t') ^ 2 + u0 ^ 2)
            ≤ Real.sqrt ((|s' - t'| + u0) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = |s' - t'| + u0 := Real.sqrt_sq (by positivity)
      dsimp [B]; linarith
    have hR0 : 0 < 2 * R u0 := mul_pos two_pos (hR_pos u0 hu0_pos)
    dsimp [g]
    rw [div_lt_iff₀ hR0]
    have hBu : B * u0 ≤ Real.sin (Real.pi / (k : ℝ)) * (D / 2) := by
      rwa [le_div_iff₀ hB_pos, mul_comm] at hu0_bound
    have hDu : D / 2 ≤ 2 * R u0 * u0 := by
      rwa [div_le_iff₀ hu0_pos] at h2R
    nlinarith
  -- Continuity of g on [u0, h']
  have hg_cont : ContinuousOn g (Set.Icc u0 h') := by
    have hy0_cont : ContinuousOn y0 (Set.Icc u0 h') := by
      refine ContinuousOn.div ?_ ?_ (fun u hu => ne_of_gt (mul_pos two_pos (lt_of_lt_of_le hu0_pos hu.1)))
      · fun_prop
      · fun_prop
    have hR_cont : ContinuousOn R (Set.Icc u0 h') :=
      ContinuousOn.sqrt ((continuousOn_const).add (hy0_cont.pow 2))
    have hL_cont : ContinuousOn L (Set.Icc u0 h') := by fun_prop
    refine hL_cont.div (continuousOn_const.mul hR_cont) fun u hu => ?_
    exact ne_of_gt (mul_pos two_pos (hR_pos u (lt_of_lt_of_le hu0_pos hu.1)))
  have hmem : Real.sin (Real.pi / (k : ℝ)) ∈ Set.Icc (g u0) (g h') :=
    ⟨le_of_lt hg_u0_lt, le_of_lt hsin_lt⟩
  obtain ⟨u, huIcc, hgu⟩ := intermediate_value_Icc (le_of_lt hu0_lt_h') hg_cont hmem
  have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos huIcc.1
  have hu_lt_h' : u < h' := lt_of_le_of_ne huIcc.2 fun heq => by
    rw [heq] at hgu; linarith
  have hRu : 0 < R u := hR_pos u hu_pos
  refine ⟨k, u, hk3, hu_pos, hu_lt_h', hRu, ?_⟩
  dsimp [g] at hgu
  rw [div_eq_iff (ne_of_gt (mul_pos two_pos hRu))] at hgu
  linarith

private lemma exists_dihedral_params (s' t' h' : ℝ)
    (hs' : 0 ≤ s') (ht' : 0 ≤ t') (hh' : 0 < h') (hst : s' ≠ t') :
    ∃ (k : ℕ) (u y0 R φ z : ℝ) (j1 : Fin k),
      1 ≤ k ∧ 0 < u ∧ u < h' ∧ (2 * z) ^ 2 = h' ^ 2 - u ^ 2 ∧
      R * Real.cos φ = s' ∧ R * Real.sin φ = -y0 ∧
      R * Real.cos (φ + 2 * Real.pi * (j1.1 : ℝ) / (k : ℝ)) = t' ∧
      R * Real.sin (φ + 2 * Real.pi * (j1.1 : ℝ) / (k : ℝ)) = u - y0 := by
  obtain ⟨k, u, hk3, hu_pos, hu_lt_h', hR_pos, hL_eq⟩ :=
    exists_tilt_angle s' t' h' hs' ht' hh' hst
  let y0 : ℝ := (t' ^ 2 - s' ^ 2 + u ^ 2) / (2 * u)
  let R : ℝ := Real.sqrt (s' ^ 2 + y0 ^ 2)
  let L : ℝ := Real.sqrt ((s' - t') ^ 2 + u ^ 2)
  let z : ℝ := Real.sqrt (h' ^ 2 - u ^ 2) / 2
  have hP0_norm : s' ^ 2 + (-y0) ^ 2 = R ^ 2 := by
    dsimp [R]
    rw [neg_sq, Real.sq_sqrt (by positivity)]
  have hP1_norm : t' ^ 2 + (u - y0) ^ 2 = R ^ 2 := by
    have hu0 : u ≠ 0 := ne_of_gt hu_pos
    have hy0_eq : 2 * u * y0 = t' ^ 2 - s' ^ 2 + u ^ 2 := by
      dsimp [y0]; field_simp
    have hsq : t' ^ 2 + (u - y0) ^ 2 = s' ^ 2 + y0 ^ 2 := by nlinarith
    dsimp [R]
    rw [hsq, Real.sq_sqrt (by positivity)]
  obtain ⟨φ, hφ_cos, hφ_sin⟩ := polar_of_norm_eq s' (-y0) R hR_pos hP0_norm
  obtain ⟨θ₁, hθ₁_cos, hθ₁_sin⟩ := polar_of_norm_eq t' (u - y0) R hR_pos hP1_norm
  have hcos_eq : Real.cos (θ₁ - φ) = Real.cos (2 * Real.pi / (k : ℝ)) := by
    have hdist_sq : (s' - t') ^ 2 + u ^ 2 = 2 * R ^ 2 * (1 - Real.cos (θ₁ - φ)) := by
      have h1 : (s' - t') ^ 2 + u ^ 2 =
          (R * Real.cos φ - R * Real.cos θ₁) ^ 2 + (R * Real.sin φ - R * Real.sin θ₁) ^ 2 := by
        have : u = (u - y0) - (-y0) := by ring
        rw [← hφ_cos, ← hθ₁_cos, ← hφ_sin, ← hθ₁_sin]
        ring
      rw [h1, Real.cos_sub]
      have hc1 := Real.sin_sq_add_cos_sq φ
      have hc2 := Real.sin_sq_add_cos_sq θ₁
      nlinarith
    have hL_sq : (s' - t') ^ 2 + u ^ 2 = 4 * R ^ 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
      have h1 : L ^ 2 = (s' - t') ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hL_eq' : L = 2 * R * Real.sin (Real.pi / (k : ℝ)) := hL_eq
      rw [← h1, hL_eq']
      ring
    have hcos2 : Real.cos (2 * Real.pi / (k : ℝ)) = 1 - 2 * Real.sin (Real.pi / (k : ℝ)) ^ 2 := by
      have : 2 * Real.pi / (k : ℝ) = 2 * (Real.pi / (k : ℝ)) := by ring
      rw [this, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (Real.pi / (k : ℝ))
      linarith
    have hR2 : 0 < R ^ 2 := by positivity
    nlinarith
  have hP1_cases := cos_eq_cos_circle R φ θ₁ (2 * Real.pi / (k : ℝ)) hcos_eq
  have hk1 : 1 ≤ k := by omega
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ex : ∃ j1 : Fin k,
      R * Real.cos (φ + 2 * Real.pi * (j1.1 : ℝ) / (k : ℝ)) = t' ∧
      R * Real.sin (φ + 2 * Real.pi * (j1.1 : ℝ) / (k : ℝ)) = u - y0 := by
    rcases hP1_cases with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · simp only [Nat.cast_one, mul_one]; linarith
      · simp only [Nat.cast_one, mul_one]; linarith
    · refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · have hang : φ + 2 * Real.pi * ((k - 1 : ℕ) : ℝ) / (k : ℝ) =
            (φ - 2 * Real.pi / (k : ℝ)) + 2 * Real.pi := by
          rw [Nat.cast_sub hk1]; push_cast; field_simp; ring
        rw [hang, Real.cos_add_two_pi]; linarith
      · have hang : φ + 2 * Real.pi * ((k - 1 : ℕ) : ℝ) / (k : ℝ) =
            (φ - 2 * Real.pi / (k : ℝ)) + 2 * Real.pi := by
          rw [Nat.cast_sub hk1]; push_cast; field_simp; ring
        rw [hang, Real.sin_add_two_pi]; linarith
  obtain ⟨j1, hj1_cos, hj1_sin⟩ := hj1_ex
  have hz_sq : (2 * z) ^ 2 = h' ^ 2 - u ^ 2 := by
    dsimp [z]
    have : 2 * (Real.sqrt (h' ^ 2 - u ^ 2) / 2) = Real.sqrt (h' ^ 2 - u ^ 2) := by ring
    rw [this, Real.sq_sqrt (by nlinarith)]
  exact ⟨k, u, y0, R, φ, z, j1, hk1, hu_pos, hu_lt_h', hz_sq,
    hφ_cos.symm, hφ_sin.symm, hj1_cos, hj1_sin⟩

private lemma trapezoid_case_ne {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hAfin : A.Finite) (hAne : A.Nonempty)
    (s' t' h' : ℝ) (hs' : 0 ≤ s') (ht' : 0 ≤ t') (hh' : 0 < h') (hst : s' ≠ t')
    (normPt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hnorm_dist : ∀ x y, dist (normPt x) (normPt y) = dist x y)
    (hnorm_mem : ∀ a : A,
      normPt a.1 = !₂[-s', 0] ∨ normPt a.1 = !₂[s', 0] ∨
      normPt a.1 = !₂[-t', h'] ∨ normPt a.1 = !₂[t', h']) :
    IsRamsey A := by
  obtain ⟨k, u, y0, R, φ, z, j1, hk1, _, _, hz_sq, hφ_cos, hφ_sin, hj1_cos, hj1_sin⟩ :=
    exists_dihedral_params s' t' h' hs' ht' hh' hst
  let f : (Bool × Fin k) × Bool → EuclideanSpace ℝ (Fin (2 + 1)) :=
    fun p => appendVec (yMap R φ k p.1) (twoPointMap z p.2)
  have hf : IsFinERamsey f (fun _ _ => True) := by
    have hprod := isFinERamsey_prod (isFinERamsey_yMap R φ k hk1) (isFinERamsey_twoPoint z)
    exact isFinERamsey_mono hprod fun _ _ _ => ⟨trivial, trivial⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let ι : A → (Bool × Fin k) × Bool := fun a =>
    if normPt a.1 = !₂[-s', 0] then ((true, j0), false)
    else if normPt a.1 = !₂[s', 0] then ((false, j0), false)
    else if normPt a.1 = !₂[-t', h'] then ((true, j1), true)
    else ((false, j1), true)
  have hcoord : ∀ a : A,
      f (ι a) 0 = normPt a.1 0 ∧
      ((normPt a.1 1 = 0 ∧ f (ι a) 1 = -y0 ∧ f (ι a) 2 = -z) ∨
       (normPt a.1 1 = h' ∧ f (ι a) 1 = u - y0 ∧ f (ι a) 2 = z)) := by
    intro a
    have hj0_cos : R * Real.cos (φ + 2 * Real.pi * (j0.1 : ℝ) / (k : ℝ)) = s' := by
      simp [j0, hφ_cos]
    have hj0_sin : R * Real.sin (φ + 2 * Real.pi * (j0.1 : ℝ) / (k : ℝ)) = -y0 := by
      simp [j0, hφ_sin]
    have happ3 : ∀ x y w : ℝ,
        appendVec (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) (!₂[w] : EuclideanSpace ℝ (Fin 1)) 0 = x ∧
        appendVec (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) (!₂[w] : EuclideanSpace ℝ (Fin 1)) 1 = y ∧
        appendVec (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) (!₂[w] : EuclideanSpace ℝ (Fin 1)) 2 = w := by
      intro x y w
      refine ⟨?_, ?_, ?_⟩
      · change Fin.append ![x, y] ![w] (Fin.castAdd 1 0) = x
        rw [Fin.append_left]; rfl
      · change Fin.append ![x, y] ![w] (Fin.castAdd 1 1) = y
        rw [Fin.append_left]; rfl
      · change Fin.append ![x, y] ![w] (Fin.natAdd 2 0) = w
        rw [Fin.append_right]; rfl
    rcases hnorm_mem a with h1 | h2 | h3 | h4
    · have hι : ι a = ((true, j0), false) := by dsimp only [ι]; split_ifs; rfl
      rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj0_cos, hj0_sin, h1]
      obtain ⟨c0, c1, c2⟩ := happ3 (-s') (-y0) (-z)
      exact ⟨by simp [c0], Or.inl ⟨by simp, c1, c2⟩⟩
    · by_cases h1 : normPt a.1 = !₂[-s', 0]
      · have hι : ι a = ((true, j0), false) := by dsimp only [ι]; split_ifs; rfl
        rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj0_cos, hj0_sin, h1]
        obtain ⟨c0, c1, c2⟩ := happ3 (-s') (-y0) (-z)
        exact ⟨by simp [c0], Or.inl ⟨by simp, c1, c2⟩⟩
      · have hι : ι a = ((false, j0), false) := by dsimp only [ι]; split_ifs; rfl
        rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj0_cos, hj0_sin, h2]
        obtain ⟨c0, c1, c2⟩ := happ3 s' (-y0) (-z)
        exact ⟨by simp [c0], Or.inl ⟨by simp, c1, c2⟩⟩
    · have h1 : normPt a.1 ≠ !₂[-s', 0] := by
        rw [h3]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
      have h2 : normPt a.1 ≠ !₂[s', 0] := by
        rw [h3]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
      have hι : ι a = ((true, j1), true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
      rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj1_cos, hj1_sin, h3]
      obtain ⟨c0, c1, c2⟩ := happ3 (-t') (u - y0) z
      exact ⟨by simp [c0], Or.inr ⟨by simp, c1, c2⟩⟩
    · have h1 : normPt a.1 ≠ !₂[-s', 0] := by
        rw [h4]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
      have h2 : normPt a.1 ≠ !₂[s', 0] := by
        rw [h4]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
      by_cases h3 : normPt a.1 = !₂[-t', h']
      · have hι : ι a = ((true, j1), true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
        rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj1_cos, hj1_sin, h3]
        obtain ⟨c0, c1, c2⟩ := happ3 (-t') (u - y0) z
        exact ⟨by simp [c0], Or.inr ⟨by simp, c1, c2⟩⟩
      · have hι : ι a = ((false, j1), true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
        rw [hι]; dsimp only [f, yMap, twoPointMap]; rw [hj1_cos, hj1_sin, h4]
        obtain ⟨c0, c1, c2⟩ := happ3 t' (u - y0) z
        exact ⟨by simp [c0], Or.inr ⟨by simp, c1, c2⟩⟩
  refine isRamsey_of_isFinERamsey_embed hf hAfin hAne ι fun a₁ a₂ => ?_
  rw [← hnorm_dist a₁.1 a₂.1]
  have hsq : dist (f (ι a₁)) (f (ι a₂)) ^ 2 = dist (normPt a₁.1) (normPt a₂.1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    obtain ⟨hx1, hyz1⟩ := hcoord a₁
    obtain ⟨hx2, hyz2⟩ := hcoord a₂
    rcases hyz1 with ⟨hn1, y1, z1⟩ | ⟨hn1, y1, z1⟩ <;>
      rcases hyz2 with ⟨hn2, y2, z2⟩ | ⟨hn2, y2, z2⟩ <;>
      rw [hx1, hx2, hn1, hn2, y1, y2, z1, z2]
    · ring
    · linear_combination hz_sq
    · linear_combination hz_sq
    · ring
  have h1 : 0 ≤ dist (f (ι a₁)) (f (ι a₂)) := dist_nonneg
  have h2 : 0 ≤ dist (normPt a₁.1) (normPt a₂.1) := dist_nonneg
  nlinarith

/--
Sets known to be Ramsey include trapezoids [Kr92].

We state it for isosceles trapezoids with vertices $(\pm s, 0)$ and $(\pm t, h)$, $h\neq 0$.
A trapezoid that is not isosceles is not spherical, so it is not Ramsey by [EGMRSS73].
-/
theorem erdos_174.variants.trapezoid (s t h : ℝ) (hh : h ≠ 0) :
    IsRamsey ({!₂[-s, 0], !₂[s, 0], !₂[-t, h], !₂[t, h]} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-s, 0], !₂[s, 0], !₂[-t, h], !₂[t, h]}
  have hAfin : A.Finite := by
    simp only [A]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have hAne : A.Nonempty := ⟨!₂[-s, 0], by simp [A]⟩
  let s' : ℝ := |s|
  let t' : ℝ := |t|
  let h' : ℝ := |h|
  have hs' : 0 ≤ s' := abs_nonneg s
  have ht' : 0 ≤ t' := abs_nonneg t
  have hh' : 0 < h' := abs_pos.mpr hh
  -- Normalize A to A' = {(-s', 0), (s', 0), (-t', h'), (t', h')} via an isometry of ℝ²
  let σ : ℝ := if 0 ≤ h then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσh : σ * h = h' := by
    dsimp [σ, h']
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
  let normPt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => !₂[x 0, σ * x 1]
  have hnorm_dist : ∀ x y, dist (normPt x) (normPt y) = dist x y := by
    intro x y
    have hsq : dist (normPt x) (normPt y) ^ 2 = dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [normPt, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (σ * x 1 - σ * y 1) ^ 2 = σ ^ 2 * (x 1 - y 1) ^ 2 := by ring
      rw [this, hσ_sq, one_mul]
    have h1 : 0 ≤ dist (normPt x) (normPt y) := dist_nonneg
    have h2 : 0 ≤ dist x y := dist_nonneg
    nlinarith
  have hnorm_mem : ∀ a : A,
      normPt a.1 = !₂[-s', 0] ∨ normPt a.1 = !₂[s', 0] ∨
      normPt a.1 = !₂[-t', h'] ∨ normPt a.1 = !₂[t', h'] := by
    intro ⟨a, ha⟩
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · by_cases hs0 : 0 ≤ s
      · left; ext idx; fin_cases idx <;> simp [normPt, s', abs_of_nonneg hs0]
      · right; left; ext idx; fin_cases idx <;> simp [normPt, s', abs_of_neg (lt_of_not_ge hs0)]
    · by_cases hs0 : 0 ≤ s
      · right; left; ext idx; fin_cases idx <;> simp [normPt, s', abs_of_nonneg hs0]
      · left; ext idx; fin_cases idx <;> simp [normPt, s', abs_of_neg (lt_of_not_ge hs0)]
    · by_cases ht0 : 0 ≤ t
      · right; right; left; ext idx; fin_cases idx <;> simp [normPt, t', abs_of_nonneg ht0, hσh]
      · right; right; right; ext idx; fin_cases idx <;>
          simp [normPt, t', abs_of_neg (lt_of_not_ge ht0), hσh]
    · by_cases ht0 : 0 ≤ t
      · right; right; right; ext idx; fin_cases idx <;> simp [normPt, t', abs_of_nonneg ht0, hσh]
      · right; right; left; ext idx; fin_cases idx <;>
          simp [normPt, t', abs_of_neg (lt_of_not_ge ht0), hσh]
  by_cases hst : s' = t'
  · -- Case 1: Rectangle (s' = t')
    let f : Bool × Bool → EuclideanSpace ℝ (Fin (1 + 1)) :=
      fun p => appendVec (twoPointMap s' p.1) (twoPointMap (h' / 2) p.2)
    have hf : IsFinERamsey f (fun _ _ => True) := by
      have hprod := isFinERamsey_prod (isFinERamsey_twoPoint s') (isFinERamsey_twoPoint (h' / 2))
      exact isFinERamsey_mono hprod fun _ _ _ => ⟨trivial, trivial⟩
    let ι : A → Bool × Bool := fun a =>
      if normPt a.1 = !₂[-s', 0] then (false, false)
      else if normPt a.1 = !₂[s', 0] then (true, false)
      else if normPt a.1 = !₂[-t', h'] then (false, true)
      else (true, true)
    have hcoord : ∀ a : A,
        f (ι a) 0 = normPt a.1 0 ∧ f (ι a) 1 = normPt a.1 1 - h' / 2 := by
      intro a
      have happ : ∀ x y : ℝ,
          appendVec (!₂[x] : EuclideanSpace ℝ (Fin 1)) (!₂[y] : EuclideanSpace ℝ (Fin 1)) 0 = x ∧
          appendVec (!₂[x] : EuclideanSpace ℝ (Fin 1)) (!₂[y] : EuclideanSpace ℝ (Fin 1)) 1 = y := by
        intro x y
        constructor
        · change Fin.append ![x] ![y] (Fin.castAdd 1 0) = x
          rw [Fin.append_left]; rfl
        · change Fin.append ![x] ![y] (Fin.natAdd 1 0) = y
          rw [Fin.append_right]; rfl
      rcases hnorm_mem a with h1 | h2 | h3 | h4
      · have hι : ι a = (false, false) := by dsimp only [ι]; split_ifs; rfl
        rw [hι]; dsimp only [f, twoPointMap]; rw [h1]
        obtain ⟨hx, hy⟩ := happ (-s') (-(h' / 2))
        rw [hx, hy]; simp
      · by_cases h1 : normPt a.1 = !₂[-s', 0]
        · have hι : ι a = (false, false) := by dsimp only [ι]; split_ifs; rfl
          rw [hι]; dsimp only [f, twoPointMap]; rw [h1]
          obtain ⟨hx, hy⟩ := happ (-s') (-(h' / 2))
          rw [hx, hy]; simp
        · have hι : ι a = (true, false) := by dsimp only [ι]; split_ifs; rfl
          rw [hι]; dsimp only [f, twoPointMap]; rw [h2]
          obtain ⟨hx, hy⟩ := happ s' (-(h' / 2))
          rw [hx, hy]; simp
      · have h1 : normPt a.1 ≠ !₂[-s', 0] := by
          rw [h3]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
        have h2 : normPt a.1 ≠ !₂[s', 0] := by
          rw [h3]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
        have hι : ι a = (false, true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
        rw [hι]; dsimp only [f, twoPointMap]; rw [h3]
        obtain ⟨hx, hy⟩ := happ (-s') (h' / 2)
        rw [hx, hy]; simp [hst]; ring
      · have h1 : normPt a.1 ≠ !₂[-s', 0] := by
          rw [h4]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
        have h2 : normPt a.1 ≠ !₂[s', 0] := by
          rw [h4]; intro heq; have := congrFun (congrArg WithLp.ofLp heq) 1; simp at this; linarith
        by_cases h3 : normPt a.1 = !₂[-t', h']
        · have hι : ι a = (false, true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
          rw [hι]; dsimp only [f, twoPointMap]; rw [h3]
          obtain ⟨hx, hy⟩ := happ (-s') (h' / 2)
          rw [hx, hy]; simp [hst]; ring
        · have hι : ι a = (true, true) := by dsimp only [ι]; split_ifs <;> first | rfl | contradiction
          rw [hι]; dsimp only [f, twoPointMap]; rw [h4]
          obtain ⟨hx, hy⟩ := happ s' (h' / 2)
          rw [hx, hy]; simp [hst]; ring
    refine isRamsey_of_isFinERamsey_embed hf hAfin hAne ι fun a₁ a₂ => ?_
    rw [← hnorm_dist a₁.1 a₂.1]
    have hsq : dist (f (ι a₁)) (f (ι a₂)) ^ 2 = dist (normPt a₁.1) (normPt a₂.1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      obtain ⟨hx1, hy1⟩ := hcoord a₁
      obtain ⟨hx2, hy2⟩ := hcoord a₂
      simp only [Fin.isValue, hx1, hy1, hx2, hy2, Real.dist_eq, sq_abs]
      ring
    have h1 : 0 ≤ dist (f (ι a₁)) (f (ι a₂)) := dist_nonneg
    have h2 : 0 ≤ dist (normPt a₁.1) (normPt a₂.1) := dist_nonneg
    nlinarith
  · -- Case 2: Non-rectangular isosceles trapezoid (s' ≠ t')
    exact trapezoid_case_ne hAfin hAne s' t' h' hs' ht' hh' hst normPt hnorm_dist hnorm_mem

end Erdos174
