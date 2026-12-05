module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Papers.arxiv_2504_04233.ParallelPathsCore
public import Papers.arxiv_2504_04233.Ticks

/-!
# Open Questions, Path-Factorization Obstructions, and Proof-Step Witnesses

Formalizes the mathematical assertions in Section 6 (Question `\label{Other Fib Polys}`) and the
witnesses documented in `README.md#formalization-notes` for `arXiv:2504.04233` under standard
Lean axioms:

- **Section 6 (Question `\label{Other Fib Polys}`)**: divisibility of path flood polynomials
  $m \mid n \implies F_{P_m}(x) \mid F_{P_n}(x)$ (via `LinearRecurrence.lucasU_dvd_lucasU_mul`),
  together with the non-existence theorem for $(m, n) = (3, 9)$: no finite simple graph $H$
  satisfies $F_{P_9}(x) = F_{P_3}(x) \cdot F_H(x)$.
- **Section 5.2 proof-step witness (`Cent Polynomial`)**: proves that whenever $\alpha_1 = 1$ in a
  composition $\alpha$ with $2 \le \ell(\alpha)$, the vertex $v_{\alpha_1 + 1} = v_2$ of
  `centipedeGraph α` has degree $6$ (`m = 2`) and at least $5$ leaf neighbors (in particular `6` for
  $\alpha = (1, 1)$ and `5` for $\alpha = (1, 2)$), so the exact `m + 2 = 4` leaf-count
  hypothesis of Lemma `\label{Shaboingboing}` fails at that step even though Theorem
  `\label{Cent Polynomial}` holds via `floodPolynomial_leafReducedGraph`.
- **Section 4.1.2 proof-exposition witness (`B formula`)**: concrete `rectGridGraph 2 3`
  extension pair illustrating the non-flooding vs. flooding sign convention in the proof prose.

## Main declarations

- **Section 6 (`\label{Other Fib Polys}`)**: `Papers.«arxiv-2504.04233».floodFibPoly_dvd_of_dvd`,
  `floodPolynomial_pathGraph_dvd_of_dvd`, `floodPolynomial_pathGraph_nine`,
  `not_exists_graph_floodPolynomial_eq_six_six_nine_one`,
  `no_graph_floodPolynomial_pathGraph_nine_eq_three_mul`.
- **Section 5.2 & 4.1.2 errata witnesses**: `compOneOne`, `compOneTwo`,
  `centipedeGraph_first_block_one_leafNeighbors_ge_five`,
  `centipedeGraph_compOneOne_leafNeighbors_witness`,
  `centipedeGraph_compOneTwo_leafNeighbors_witness`, `bFormula_extension_witness`.

## Source correspondence

Formalizes Section 6 (Question `\label{Other Fib Polys}`) and the counterexamples/witnesses
corresponding to Section 5.2 (`\label{Cent Polynomial}` proof, `main.tex:2619`) and Section 4.1.2
(`\label{B formula}` proof, `main.tex:2013-2017`) of `arXiv:2504.04233`
(`main.tex`).

## Formalization notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph Combinatorics.Grid

section Section6OtherFibPolys

/-- If `m ∣ n`, then `floodFibPoly m ∣ floodFibPoly n` in `Polynomial ℤ`. -/
theorem floodFibPoly_dvd_of_dvd {m n : ℕ} (h : m ∣ n) : floodFibPoly m ∣ floodFibPoly n := by
  rcases h with ⟨k, rfl⟩
  rw [floodFibPoly_def, floodFibPoly_def]
  exact mul_dvd_mul_left Polynomial.X (LinearRecurrence.lucasU_dvd_lucasU_mul _ _ m k)

/-- Question `\label{Other Fib Polys}`: for `1 ≤ m` and `1 ≤ n`, if `m ∣ n`, then
`floodPolynomial (pathGraph m) ∣ floodPolynomial (pathGraph n)`. -/
theorem floodPolynomial_pathGraph_dvd_of_dvd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m ∣ n) :
    floodPolynomial (pathGraph m) ∣ floodPolynomial (pathGraph n) := by
  rw [floodPolynomial_pathGraph_eq_floodFibPoly hm, floodPolynomial_pathGraph_eq_floodFibPoly hn]
  exact floodFibPoly_dvd_of_dvd h

/-- Explicit polynomial $F_{P_9}(x) = x^9 + 7x^8 + 15x^7 + 10x^6 + x^5$. -/
theorem floodPolynomial_pathGraph_nine :
    floodPolynomial (pathGraph 9) =
      Polynomial.X ^ 9 + 7 * Polynomial.X ^ 8 + 15 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 6 +
        Polynomial.X ^ 5 := by
  have h3 : floodFibPoly 3 = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    rw [floodFibPoly_add_two 1, floodFibPoly_two, floodFibPoly_one]; ring
  have h4 : floodFibPoly 4 = Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 := by
    rw [floodFibPoly_add_two 2, h3, floodFibPoly_two]; ring
  have h5 : floodFibPoly 5 = Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
    rw [floodFibPoly_add_two 3, h4, h3]; ring
  have h6 : floodFibPoly 6 = Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 4 := by
    rw [floodFibPoly_add_two 4, h5, h4]; ring
  have h7 : floodFibPoly 7 =
      Polynomial.X ^ 7 + 5 * Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + Polynomial.X ^ 4 := by
    rw [floodFibPoly_add_two 5, h6, h5]; ring
  have h8 : floodFibPoly 8 =
      Polynomial.X ^ 8 + 6 * Polynomial.X ^ 7 + 10 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 := by
    rw [floodFibPoly_add_two 6, h7, h6]; ring
  rw [floodPolynomial_pathGraph_eq_floodFibPoly (by decide), floodFibPoly_add_two 7, h8, h7]
  ring

private lemma coeff_targetQuotientPoly (k : ℕ) :
    (Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 +
      Polynomial.X ^ 3 : Polynomial ℤ).coeff k =
      if k = 6 then 1 else if k = 5 then 6 else if k = 4 then 9 else if k = 3 then 1 else 0 := by
  have h6 : (6 : Polynomial ℤ) = Polynomial.C 6 := rfl
  have h9 : (9 : Polynomial ℤ) = Polynomial.C 9 := rfl
  rw [h6, h9]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> omega

/-- No finite simple graph `H` on `W` has flood polynomial $x^6 + 6x^5 + 9x^4 + x^3$. -/
theorem not_exists_graph_floodPolynomial_eq_six_six_nine_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) :
    floodPolynomial H ≠
      Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
  classical
  intro hH
  let P : Polynomial ℤ :=
    Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 + Polynomial.X ^ 3
  have hPcoeff : ∀ k, P.coeff k =
      if k = 6 then 1 else if k = 5 then 6 else if k = 4 then 9 else if k = 3 then 1 else 0 :=
    coeff_targetQuotientPoly
  have hnatdegP : P.natDegree = 6 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hPcoeff]; decide))
    rw [hPcoeff]; split_ifs <;> omega
  have hcard : Fintype.card W = 6 := by
    rw [card_eq_natDegree_floodPolynomial H, hH]; exact hnatdegP
  have hnonempty : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hc5 : (floodPolynomial H).coeff 5 = 6 := by
    rw [hH, coeff_targetQuotientPoly]; decide
  have hc4 : (floodPolynomial H).coeff 4 = 9 := by
    rw [hH, coeff_targetQuotientPoly]; decide
  have hc3 : (floodPolynomial H).coeff 3 = 1 := by
    rw [hH, coeff_targetQuotientPoly]; decide
  have hfc5 : floodCount H 5 = 6 := by
    have h := coeff_floodPolynomial H 5
    rw [hc5] at h
    exact Int.natCast_inj.mp h.symm
  have hLcard : (isolatedOrLeafFinset H).card = 0 := by
    rw [card_isolatedOrLeafFinset_eq_sub_floodCount H, hcard, hfc5]
  have hLempty : isolatedOrLeafFinset H = ∅ := Finset.card_eq_zero.mp hLcard
  have hTcard : (triggersFinset H).card = 6 := by
    have h := card_triggersFinset_eq H (by omega : 2 ≤ Fintype.card W)
    rw [hcard, hc5, hc4, hfc5] at h
    norm_num at h
    exact Int.natCast_inj.mp h
  let deg2 : Finset W := Finset.univ.filter fun w ↦ H.degree w = 2
  have hsum_deg2 : 2 * (triggersFinset H).card ≤ ∑ w ∈ deg2, 2 := by
    have hleft : 2 * (triggersFinset H).card =
        ∑ S ∈ triggersFinset H, (deg2.filter (· ∈ S)).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const (s := triggersFinset H) (b := 2)]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨u, v, huv, rfl, _, hu, hv⟩ :=
        isTrigger_iff_degree_eq_two.mp (mem_triggersFinset.mp hS)
      have hu2 : u ∈ deg2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hv2 : v ∈ deg2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hsub : deg2.filter (· ∈ ({u, v} : Finset W)) = {u, v} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [hsub, Finset.card_pair huv]
    have hswap : (∑ S ∈ triggersFinset H, (deg2.filter (· ∈ S)).card) =
        ∑ w ∈ deg2, ((triggersFinset H).filter (w ∈ ·)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hright : (∑ w ∈ deg2, ((triggersFinset H).filter (w ∈ ·)).card) ≤ ∑ w ∈ deg2, 2 := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw2 : H.degree w = 2 := (Finset.mem_filter.mp hw).2
      have hsub : (triggersFinset H).filter (w ∈ ·) ⊆
          (H.neighborFinset w).image (fun u ↦ ({w, u} : Finset W)) := by
        intro S hS
        obtain ⟨hST, hwS⟩ := Finset.mem_filter.mp hS
        obtain ⟨a, b, _, rfl, hadj, _, _⟩ := isTrigger_iff.mp (mem_triggersFinset.mp hST)
        rcases Finset.mem_insert.mp hwS with rfl | hwb
        · exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset H w b).mpr hadj, rfl⟩
        · rw [Finset.mem_singleton.mp hwb]
          exact Finset.mem_image.mpr
            ⟨a, (mem_neighborFinset H b a).mpr hadj.symm, Finset.pair_comm b a⟩
      calc ((triggersFinset H).filter (w ∈ ·)).card
          ≤ ((H.neighborFinset w).image (fun u ↦ ({w, u} : Finset W))).card :=
              Finset.card_le_card hsub
        _ ≤ (H.neighborFinset w).card := Finset.card_image_le
        _ = H.degree w := rfl
        _ = 2 := hw2
    omega
  have hdeg2_univ : deg2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle_univ : deg2.card ≤ Fintype.card W := Finset.card_le_univ deg2
    have hsum : ∑ _ ∈ deg2, (2 : ℕ) = 2 * deg2.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hdeg2 : ∀ w : W, H.degree w = 2 := fun w ↦ by
    have hmem : w ∈ deg2 := by rw [hdeg2_univ]; exact Finset.mem_univ w
    exact (Finset.mem_filter.mp hmem).2
  have hfc3 : floodCount H 3 = 1 := by
    have h := coeff_floodPolynomial H 3
    rw [hc3] at h
    exact Int.natCast_inj.mp h.symm
  obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hfc3
  have hCmem : C ∈ (floodFinsets H).filter fun C ↦ C.card = 3 := by
    rw [hCeq]; exact Finset.mem_singleton_self C
  obtain ⟨hCfl, hCcard⟩ := Finset.mem_filter.mp hCmem
  have hCcCard : Cᶜ.card = 3 := by rw [Finset.card_compl, hcard, hCcard]
  have hCcNe : Cᶜ ≠ C := by
    intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hx' : x ∈ Cᶜ := h.symm ▸ hx
    exact (Finset.mem_compl.mp hx') hx
  have hCcIndep : ∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, ¬ H.Adj x y := by
    intro x hx y hy hadj
    have htrig : IsTrigger H {x, y} :=
      isTrigger_pair_iff_degree_eq_two.mpr ⟨H.ne_of_adj hadj, hadj, hdeg2 x, hdeg2 y⟩
    have hsub : ({x, y} : Finset W) ⊆ Cᶜ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · exact (Finset.mem_singleton.mp hz') ▸ hy
    exact not_mem_floodFinsets_of_isTrigger htrig
      (by simpa [Finset.coe_compl] using Finset.coe_subset.mpr hsub) hCfl
  let E_cut : Finset (W × W) := (C ×ˢ Cᶜ).filter fun p ↦ H.Adj p.1 p.2
  have hE1 : E_cut.card = 6 := by
    have hcard_prod : E_cut.card = ∑ v ∈ Cᶜ, (C.filter fun u ↦ H.Adj u v).card := by
      rw [Finset.card_filter]
      change (∑ p ∈ C ×ˢ Cᶜ, if H.Adj p.1 p.2 then 1 else 0) = _
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_filter]
    have hfib : ∀ v ∈ Cᶜ, (C.filter fun u ↦ H.Adj u v).card = 2 := fun v hv ↦ by
      have heq : C.filter (fun u ↦ H.Adj u v) = H.neighborFinset v := by
        ext u
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2.symm, fun hadj ↦ ⟨by
          by_contra huC
          exact hCcIndep u (Finset.mem_compl.mpr huC) v hv hadj.symm, hadj.symm⟩⟩
      rw [heq, H.card_neighborFinset_eq_degree, hdeg2 v]
    rw [hcard_prod, Finset.sum_congr rfl hfib, Finset.sum_const, hCcCard, smul_eq_mul]
  have hE2 : E_cut.card = ∑ u ∈ C, (Cᶜ.filter fun v ↦ H.Adj u v).card := by
    rw [Finset.card_filter]
    change (∑ p ∈ C ×ˢ Cᶜ, if H.Adj p.1 p.2 then 1 else 0) = _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  have hbound : ∀ u ∈ C, (Cᶜ.filter fun v ↦ H.Adj u v).card ≤ 2 := fun u _ ↦ by
    have hsub : Cᶜ.filter (fun v ↦ H.Adj u v) ⊆ H.neighborFinset u := fun v hv ↦
      (mem_neighborFinset H u v).mpr (Finset.mem_filter.mp hv).2
    calc (Cᶜ.filter fun v ↦ H.Adj u v).card
        ≤ (H.neighborFinset u).card := Finset.card_le_card hsub
      _ = H.degree u := rfl
      _ = 2 := hdeg2 u
  have hsum_eq : ∑ u ∈ C, (Cᶜ.filter fun v ↦ H.Adj u v).card = ∑ _ ∈ C, 2 := by
    rw [← hE2, hE1, Finset.sum_const, hCcard, smul_eq_mul]
  have hall2 : ∀ u ∈ C, (Cᶜ.filter fun v ↦ H.Adj u v).card = 2 :=
    (Finset.sum_eq_sum_iff_of_le hbound).mp hsum_eq
  have hCcFlood : Cᶜ ∈ floodFinsets H := by
    rw [mem_floodFinsets, ← isFloodingCascadeSet_cascadeStep_iff]
    suffices hstep : cascadeStep H ((Cᶜ : Finset W) : Set W) = Set.univ by
      rw [hstep]; exact isFloodingCascadeSet_univ H
    ext u
    simp only [Set.mem_univ, iff_true, mem_cascadeStep, Finset.mem_coe]
    by_cases hu : u ∈ Cᶜ
    · exact Or.inl hu
    · have huC : u ∈ C := by simpa using hu
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ :=
        Finset.one_lt_card.mp (by rw [hall2 u huC]; decide : 1 < (Cᶜ.filter (H.Adj u ·)).card)
      obtain ⟨hv₁C, huv₁⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂C, huv₂⟩ := Finset.mem_filter.mp hv₂
      exact Or.inr ⟨v₁, hv₁C, v₂, hv₂C, hne, huv₁, huv₂⟩
  have hCcMem : Cᶜ ∈ (floodFinsets H).filter fun D ↦ D.card = 3 :=
    Finset.mem_filter.mpr ⟨hCcFlood, hCcCard⟩
  rw [hCeq, Finset.mem_singleton] at hCcMem
  exact hCcNe hCcMem

universe u

/-- Question `\label{Other Fib Polys}`: there exists no finite graph `H` (in any type universe
`u`) satisfying $F_{P_9}(x) = F_{P_3}(x) \cdot F_H(x)$. -/
theorem no_graph_floodPolynomial_pathGraph_nine_eq_three_mul :
    ¬ ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      floodPolynomial (pathGraph 9) = floodPolynomial (pathGraph 3) * floodPolynomial H := by
  rintro ⟨W, _, H, hmul⟩
  have hp3 : floodPolynomial (pathGraph 3) = Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    rw [floodPolynomial_pathGraph_eq_floodFibPoly (by decide), floodFibPoly_add_two 1,
      floodFibPoly_two, floodFibPoly_one]
    ring
  have hprod : floodPolynomial (pathGraph 3) * floodPolynomial H =
      floodPolynomial (pathGraph 3) *
        (Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 + Polynomial.X ^ 3) := by
    rw [← hmul, floodPolynomial_pathGraph_nine, hp3]; ring
  exact not_exists_graph_floodPolynomial_eq_six_six_nine_one H
    (mul_left_cancel₀ (floodPolynomial_ne_zero (pathGraph 3)) hprod)

end Section6OtherFibPolys

section ErrataWitnesses

/-- The composition $(1, 1) \vDash 2$. -/
def compOneOne : Composition 2 where
  blocks := [1, 1]
  blocks_pos := by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  blocks_sum := by decide

/-- The composition $(1, 2) \vDash 3$. -/
def compOneTwo : Composition 3 where
  blocks := [1, 2]
  blocks_pos := by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  blocks_sum := by decide

/-- Whenever $\alpha_1 = 1$ in a composition `α : Composition s` with `2 ≤ α.length`, the left
spine endpoint `v₁ = .inl ⟨0, _⟩` of `centipedeGraph α` is a leaf, so spine vertex
`v₂ = .inl ⟨1, _⟩` has degree `6` (`m = 2`) and at least `5` leaf neighbors (`≠ 4 = m + 2`). -/
theorem centipedeGraph_first_block_one_leafNeighbors_ge_five {s : ℕ} (α : Composition s)
    (h2 : 2 ≤ α.length) (ha1 : α.blocksFun ⟨0, by omega⟩ = 1) :
    let G := centipedeGraph α
    have hs1 : 1 < s + 1 := by
      have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
      simp only [α.sizeUpTo_zero, zero_add] at h1
      have hst := α.sizeUpTo_strict_mono (by omega : 1 < α.length)
      rw [show (1 : ℕ) + 1 = 2 from rfl] at hst
      have hle := α.monotone_sizeUpTo (by omega : 2 ≤ α.length)
      rw [α.sizeUpTo_length] at hle
      omega
    let v₀ : Fin (s + 1) := ⟨0, by omega⟩
    let v₁ : Fin (s + 1) := ⟨1, hs1⟩
    G.IsLeaf (.inl v₀) ∧ (G.neighborSet (.inl v₁)).ncard = 6 ∧
      5 ≤ (G.leafNeighbors (.inl v₁)).ncard ∧ (G.leafNeighbors (.inl v₁)).ncard ≠ 4 := by
  classical
  have h1 := α.sizeUpTo_succ' ⟨0, by omega⟩
  simp only [α.sizeUpTo_zero, zero_add] at h1
  have hst := α.sizeUpTo_strict_mono (by omega : 1 < α.length)
  rw [show (1 : ℕ) + 1 = 2 from rfl] at hst
  have hle := α.monotone_sizeUpTo (by omega : 2 ≤ α.length)
  rw [α.sizeUpTo_length] at hle
  have hs1 : 1 < s := by omega
  have h1s : 1 < s + 1 := by omega
  let G := centipedeGraph α
  let v₀ : Fin (s + 1) := ⟨0, by omega⟩
  let v₁ : Fin (s + 1) := ⟨1, h1s⟩
  let v₂ : Fin (s + 1) := ⟨2, by omega⟩
  have hd1_mem : 1 ∈ compDescentFinset α := by
    refine mem_compDescentFinset_iff.mpr ⟨1, le_rfl, h2, ?_⟩
    rw [h1, ha1]
  let d₁ : compDescentFinset α := ⟨1, hd1_mem⟩
  have hnot0 : ∀ d : compDescentFinset α, d.1 ≠ 0 := fun d ↦ by
    have := (Finset.mem_Icc.mp (compDescentFinset_subset_Icc α d.2)).1
    omega
  have hv₀_leaf : G.IsLeaf (.inl v₀) := by
    refine ⟨.inl v₁, by simp [G, v₀, v₁, pathGraph_adj], fun w hw ↦ ?_⟩
    rcases w with j | ⟨d, r⟩
    · simp only [G, centipedeGraph_adj_inl_inl, pathGraph_adj, v₀] at hw
      exact congrArg Sum.inl (Fin.ext (by dsimp [v₁]; omega))
    · simp only [G, centipedeGraph_adj_inl_inr, v₀] at hw
      exact absurd hw.symm (hnot0 d)
  let N₆ : Finset (Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)) :=
    {.inl v₀, .inl v₂, .inr (d₁, 0), .inr (d₁, 1), .inr (d₁, 2), .inr (d₁, 3)}
  have hN₆_card : N₆.card = 6 := by
    have hv02 : (Sum.inl v₀ : Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)) ≠ .inl v₂ := by
      intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp [v₀, v₂] at this; omega
    rw [Finset.card_insert_of_notMem (by simp [v₀, v₂]),
      Finset.card_insert_of_notMem (by simp [v₂]),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
          true_and]
        decide),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
          true_and]
        decide),
      Finset.card_pair (by
        simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
        decide)]
  have hN_eq : G.neighborSet (.inl v₁) = (N₆ : Set _) := by
    ext w
    simp only [mem_neighborSet, Finset.mem_coe, N₆, Finset.mem_insert, Finset.mem_singleton]
    rcases w with j | ⟨d, r⟩
    · simp only [G, centipedeGraph_adj_inl_inl, pathGraph_adj, v₁, Sum.inl.injEq, reduceCtorEq,
        or_false]
      constructor
      · intro hj; rcases hj with hj | hj
        · right; exact Fin.ext (by dsimp [v₂]; omega)
        · left; exact Fin.ext (by dsimp [v₀]; omega)
      · rintro (rfl | rfl) <;> dsimp [v₀, v₂] <;> omega
    · simp only [G, centipedeGraph_adj_inl_inr, v₁, reduceCtorEq, false_or, Sum.inr.injEq,
        Prod.mk.injEq]
      constructor
      · intro hd
        have hdeq : d = d₁ := Subtype.ext hd.symm
        subst hdeq
        fin_cases r <;> simp
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
  have hdeg : (G.neighborSet (.inl v₁)).ncard = 6 := by
    rw [hN_eq, Set.ncard_coe_finset, hN₆_card]
  let L₅ : Finset (Fin (s + 1) ⊕ (compDescentFinset α × Fin 4)) :=
    {.inl v₀, .inr (d₁, 0), .inr (d₁, 1), .inr (d₁, 2), .inr (d₁, 3)}
  have hL₅_card : L₅.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
          true_and]
        decide),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
          true_and]
        decide),
      Finset.card_pair (by
        simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
        decide)]
  have hL₅_sub : (L₅ : Set _) ⊆ G.leafNeighbors (.inl v₁) := by
    intro w hw
    simp only [Finset.mem_coe, L₅, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [G, v₀, v₁, pathGraph_adj], hv₀_leaf⟩
    · exact ⟨rfl, isLeaf_centipedeGraph_inr α _⟩
    · exact ⟨rfl, isLeaf_centipedeGraph_inr α _⟩
    · exact ⟨rfl, isLeaf_centipedeGraph_inr α _⟩
    · exact ⟨rfl, isLeaf_centipedeGraph_inr α _⟩
  have hL₅_le : 5 ≤ (G.leafNeighbors (.inl v₁)).ncard := by
    rw [← hL₅_card, ← Set.ncard_coe_finset L₅]
    exact Set.ncard_le_ncard hL₅_sub (Set.toFinite _)
  have hne4 : (G.leafNeighbors (.inl v₁)).ncard ≠ 4 := by omega
  exact ⟨hv₀_leaf, hdeg, hL₅_le, hne4⟩

/-- Concrete counterexample for the `Lemma \label{Shaboingboing}` invocation at `main.tex:2619`
with $\alpha = (1, 1)$: in `centipedeGraph compOneOne`, spine vertex `v₂ = .inl 1` has degree
`6` (`m = 2`) and `6` leaf neighbors (`≠ 4`), while `Cent Polynomial` still holds. -/
theorem centipedeGraph_compOneOne_leafNeighbors_witness :
    let G := centipedeGraph compOneOne
    (G.neighborSet (.inl 1)).ncard = 6 ∧
      (G.leafNeighbors (.inl 1)).ncard = 6 ∧
      (G.leafNeighbors (.inl 1)).ncard ≠ 4 ∧
      floodPolynomial G =
        floodPolynomial (pathGraph 3) * floodPolynomial (pathGraph 2) *
          floodPolynomial (pathGraph 2) := by
  classical
  have hgen := centipedeGraph_first_block_one_leafNeighbors_ge_five compOneOne (by decide) rfl
  have hgen_leaf : (centipedeGraph compOneOne).IsLeaf (.inl 0) := hgen.1
  have hdeg : ((centipedeGraph compOneOne).neighborSet (.inl 1)).ncard = 6 := hgen.2.1
  have hsub : (centipedeGraph compOneOne).leafNeighbors (.inl 1) ⊆
      (centipedeGraph compOneOne).neighborSet (.inl 1) := fun _ hw ↦ hw.1
  have hv₂_leaf : (centipedeGraph compOneOne).IsLeaf (.inl 2) := by
    refine ⟨.inl 1, by simp [pathGraph_adj], fun w hw ↦ ?_⟩
    rcases w with j | ⟨d, _⟩
    · simp only [centipedeGraph_adj_inl_inl, pathGraph_adj] at hw
      fin_cases j <;> revert hw <;> decide
    · have hd := Finset.mem_Icc.mp (compDescentFinset_subset_Icc compOneOne d.2)
      simp only [centipedeGraph_adj_inl_inr] at hw
      have h2val : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [h2val] at hw
      omega
  have hns_sub : (centipedeGraph compOneOne).neighborSet (.inl 1) ⊆
      (centipedeGraph compOneOne).leafNeighbors (.inl 1) := fun w hw ↦ by
    refine ⟨hw, ?_⟩
    rcases w with j | ⟨d, r⟩
    · simp only [mem_neighborSet, centipedeGraph_adj_inl_inl, pathGraph_adj] at hw
      fin_cases j
      · exact hgen_leaf
      · exfalso; revert hw; decide
      · exact hv₂_leaf
    · exact isLeaf_centipedeGraph_inr compOneOne _
  have hleaves_eq : (centipedeGraph compOneOne).leafNeighbors (.inl 1) =
      (centipedeGraph compOneOne).neighborSet (.inl 1) := Set.Subset.antisymm hsub hns_sub
  have hpoly : floodPolynomial (centipedeGraph compOneOne) =
      floodPolynomial (pathGraph 3) * floodPolynomial (pathGraph 2) *
        floodPolynomial (pathGraph 2) := by
    rw [floodPolynomial_centipedeGraph (by decide) compOneOne,
      prod_blocksFun_eq_list_map_prod compOneOne (fun m ↦ floodPolynomial (pathGraph (m + 1)))]
    have hlen : compOneOne.length = 2 := rfl
    have hbl : compOneOne.blocks = [1, 1] := rfl
    rw [hlen, hbl]
    simp [mul_assoc]
  exact ⟨hdeg, hleaves_eq ▸ hdeg, by rw [hleaves_eq, hdeg]; decide, hpoly⟩

/-- Concrete counterexample for the `Lemma \label{Shaboingboing}` invocation at `main.tex:2619`
with $\alpha = (1, 2)$ (where $\alpha_2 = 2 > 1$): in `centipedeGraph compOneTwo`, spine vertex
`v₂ = .inl 1` has degree `6` (`m = 2`) and `5` leaf neighbors (`≠ 4`), while `Cent Polynomial`
still holds. -/
theorem centipedeGraph_compOneTwo_leafNeighbors_witness :
    let G := centipedeGraph compOneTwo
    (G.neighborSet (.inl 1)).ncard = 6 ∧
      (G.leafNeighbors (.inl 1)).ncard = 5 ∧
      (G.leafNeighbors (.inl 1)).ncard ≠ 4 ∧
      floodPolynomial G =
        floodPolynomial (pathGraph 3) * floodPolynomial (pathGraph 2) *
          floodPolynomial (pathGraph 3) := by
  classical
  have hgen := centipedeGraph_first_block_one_leafNeighbors_ge_five compOneTwo (by decide) rfl
  have hdeg : ((centipedeGraph compOneTwo).neighborSet (.inl 1)).ncard = 6 := hgen.2.1
  have hgen5 : 5 ≤ ((centipedeGraph compOneTwo).leafNeighbors (.inl 1)).ncard := hgen.2.2.1
  have hv₂_not_leaf : ¬ (centipedeGraph compOneTwo).IsLeaf (.inl 2) := fun h ↦ by
    have hadj1 : (centipedeGraph compOneTwo).Adj (.inl 2) (.inl 1) := by
      simp [pathGraph_adj]
    have hadj3 : (centipedeGraph compOneTwo).Adj (.inl 2) (.inl 3) := by
      simp [pathGraph_adj]
    have heq := h.eq_of_adj hadj1 hadj3
    revert heq; decide
  have hnot_mem : Sum.inl (2 : Fin 4) ∉ (centipedeGraph compOneTwo).leafNeighbors (.inl 1) :=
    fun h ↦ hv₂_not_leaf h.2
  have hv₂_mem : Sum.inl (2 : Fin 4) ∈ (centipedeGraph compOneTwo).neighborSet (.inl 1) := by
    simp [mem_neighborSet, pathGraph_adj]
  have hlt : ((centipedeGraph compOneTwo).leafNeighbors (.inl 1)).ncard <
      ((centipedeGraph compOneTwo).neighborSet (.inl 1)).ncard :=
    Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨fun _ hw ↦ hw.1, fun h ↦
      hnot_mem (h ▸ hv₂_mem)⟩) (Set.toFinite _)
  have hleaves : ((centipedeGraph compOneTwo).leafNeighbors (.inl 1)).ncard = 5 := by omega
  have hpoly : floodPolynomial (centipedeGraph compOneTwo) =
      floodPolynomial (pathGraph 3) * floodPolynomial (pathGraph 2) *
        floodPolynomial (pathGraph 3) := by
    rw [floodPolynomial_centipedeGraph (by decide) compOneTwo,
      prod_blocksFun_eq_list_map_prod compOneTwo (fun m ↦ floodPolynomial (pathGraph (m + 1)))]
    have hlen : compOneTwo.length = 2 := rfl
    have hbl : compOneTwo.blocks = [1, 2] := rfl
    rw [hlen, hbl]
    simp [mul_assoc]
  exact ⟨hdeg, hleaves, by rw [hleaves]; decide, hpoly⟩

/-- Witness on `rectGridGraph 2 3` for the phrasing slip in the proof of Lemma `\label{B formula}`
(`main.tex:2015`): extending `C₀ = {(0, 0), (0, 1)} ∈ nonFloodingParallelPathFinsets 2` by
`(0, 2)` stays in `nonFloodingParallelPathFinsets 3` (avoiding the flooding condition of Lemma
`\label{2xn flooding conditions}`), whereas extending by `(1, 2)` meets the flooding condition
of Lemma `\label{2xn flooding conditions}` and floods `rectGridGraph 2 3`. -/
theorem bFormula_extension_witness :
    let C₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1)}
    let C_nf : Finset (Fin 2 × Fin 3) := insert (0, 2) C₀
    let C_fl : Finset (Fin 2 × Fin 3) := insert (1, 2) C₀
    C_nf ∈ nonFloodingParallelPathFinsets 3 ∧
      ¬ IsFloodingCascadeSet (rectGridGraph 2 3) (C_nf : Set (Fin 2 × Fin 3)) ∧
      C_fl ∈ floodFinsets (rectGridGraph 2 3) ∧
      C_fl ∉ nonFloodingParallelPathFinsets 3 := by
  classical
  let C₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1)}
  let C_nf : Finset (Fin 2 × Fin 3) := insert (0, 2) C₀
  let C_fl : Finset (Fin 2 × Fin 3) := insert (1, 2) C₀
  have hnf_fl : ¬ IsFloodingCascadeSet (rectGridGraph 2 3) (C_nf : Set (Fin 2 × Fin 3)) := by
    rw [isFloodingCascadeSet_coe_iff_cascadeFinsetSeq]
    decide
  have hnf_ppp : HasParallelPathProperty (C_nf : Set (Fin 2 × Fin 3)) := by
    rw [← mem_parallelPathFinsets, mem_parallelPathFinsets_iff_colSlice]
    refine ⟨fun _ ↦ ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, fun l hl ↦ ?_⟩
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · exact Or.inl ⟨0, by decide⟩
    · exact Or.inl ⟨0, by decide⟩
  have hfl : C_fl ∈ floodFinsets (rectGridGraph 2 3) := by
    rw [mem_floodFinsets, isFloodingCascadeSet_coe_iff_cascadeFinsetSeq]
    decide
  refine ⟨mem_nonFloodingParallelPathFinsets.mpr ⟨hnf_ppp, hnf_fl⟩, hnf_fl, hfl, fun h ↦ ?_⟩
  exact (mem_nonFloodingParallelPathFinsets.mp h).2 (mem_floodFinsets.mp hfl)

end ErrataWitnesses

end Papers.arxiv_2504_04233
