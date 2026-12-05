module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Rafael Filipe, Rafael
   Miyazaki, "A note on the maximum ratio between chromatic number and clique number",
   arXiv:2512.16062, https://arxiv.org/abs/2512.16062. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16062.Defs

import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Greedy Coloring and Asymptotic Upper Bound on the Chromatic-to-Clique Ratio for `arXiv:2512.16062`

This module formalizes the conditional equality `D = M` between the diagonal and off-diagonal
Ramsey logarithmic growth rates, Erdős's greedy coloring bound (in both induced-subgraph and
general `SimpleGraph.Subgraph` formulations), and the asymptotic upper bound
`limsup_{n → ∞} g(n) ≤ M ^ 2` of Igor Araujo, Rafael Filipe, and Rafael Miyazaki,
*On the maximum ratio between chromatic number and clique number* (`arXiv:2512.16062`), using
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `diagRamseyLimSup_eq_offDiagRamseyLimSup`: under `SimpleGraph.WeakMultRamseyDiagonalConjecture`,
  `diagRamseyLimSup = offDiagRamseyLimSup` (`D = M`).
- `chromaticNumber_le_div_add_of_forall_induce_indepNum`,
  `chromaticNumber_le_div_add_of_forall_subgraph_indepNum`: Erdős's greedy coloring bound
  `χ(G) ≤ |V| / r + m₀` in both induced-subgraph and general `SimpleGraph.Subgraph` forms.
- `lt_cliqueRamsey_cliqueNum_succ_indepNum_succ`: every finite simple graph `H` satisfies
  `Nat.card W < cliqueRamsey (H.cliqueNum + 1) (H.indepNum + 1)`.
- `eventually_logb_le_mul_sqrt_of_lt_cliqueRamsey`: for every `η > 0`, eventually in `m`,
  `1 ≤ s ≤ t` and `m < cliqueRamsey (s + 1) (t + 1)` imply
  `Real.logb 2 m ≤ (offDiagRamseyLimSup + η) * Real.sqrt (s * t)`.
- `eventually_normalizedMaxRatio_le`, `isBoundedUnder_le_normalizedMaxRatio`,
  `isCoboundedUnder_ge_normalizedMaxRatio`, `isCoboundedUnder_le_normalizedMaxRatio`,
  `isBoundedUnder_ge_normalizedMaxRatio`, `limsup_normalizedMaxRatio_le`: asymptotic upper bound
  `limsup_{n → ∞} g(n) ≤ M ^ 2` and filter boundedness/coboundedness of `normalizedMaxRatio`.

## Source correspondence

Corresponds to `maxratio.tex`:
- Section 2: `\label{thm:upper}` (lines 201–206), `\label{fact}`
  (lines 213–226), `\label{lem:erdos}` (lines 260–265), and the proof of `\label{thm:upper}`
  including `\eqref{eq:bound.logm}` (lines 269–305).

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph

namespace Papers.arxiv_2512_16062

/-! ### 1. Boundedness Helpers for Diagonal Ramsey Growth and Conditional Equality `D = M` -/

section FactSection

private lemma logb_cliqueRamsey_diag_div_le_two (k : ℕ) :
    Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 : 1 ≤ cliqueRamsey k k :=
      (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hk hk)
    have hle : (cliqueRamsey k k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      calc (cliqueRamsey k k : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) :=
            by exact_mod_cast cliqueRamsey_diag_le_four_pow k
        _ = (2 : ℝ) ^ (2 * k) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [div_le_iff₀ hk_pos]
    calc Real.logb 2 (cliqueRamsey k k : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * k)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1) hle
      _ = 2 * (k : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring

private lemma isBoundedUnder_le_logb_cliqueRamsey_diag :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) :=
  Filter.isBoundedUnder_of ⟨2, logb_cliqueRamsey_diag_div_le_two⟩

/-- Under `SimpleGraph.WeakMultRamseyDiagonalConjecture`, the diagonal and off-diagonal asymptotic
Ramsey logarithmic growth rates coincide: `diagRamseyLimSup = offDiagRamseyLimSup`. -/
theorem diagRamseyLimSup_eq_offDiagRamseyLimSup
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) :
    diagRamseyLimSup = offDiagRamseyLimSup := by
  refine le_antisymm diagRamseyLimSup_le_offDiagRamseyLimSup (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set D : ℝ := diagRamseyLimSup with hD_def
  set D' : ℝ := D + ε / 2 with hD'_def
  have hDD' : D < D' := by linarith [hD'_def]
  have hev : ∀ᶠ k : ℕ in atTop, Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) < D' := by
    rw [hD_def, diagRamseyLimSup_def] at hDD'
    exact Filter.eventually_lt_of_limsup_lt hDD' isBoundedUnder_le_logb_cliqueRamsey_diag
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (1 + 2 * D' / ε)
  set K : ℕ := max 2 (max K₀ K₁)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKK₀ : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK₁ : K₁ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  rw [offDiagRamseyLimSup_def]
  refine Filter.limsup_le_of_le isCoboundedUnder_le_offDiagRamseyMaxRatio ?_
  filter_upwards [eventually_ge_atTop (K ^ 2)] with t ht
  obtain ⟨s, hs1, hst, hmax⟩ := exists_le_offDiagRamseyMaxRatio (by nlinarith : 1 ≤ t)
  rw [hmax]
  have hKm1_sq : (K - 1) ^ 2 ≤ s * t - 1 := by
    have hst_ge : K ^ 2 ≤ s * t := by nlinarith
    have h1 : (K - 1) ^ 2 + 1 ≤ K ^ 2 := by zify [show 1 ≤ K by omega]; nlinarith
    omega
  set k : ℕ := Nat.sqrt (s * t - 1) + 1
  have hKk : K ≤ k := by
    have hle : K - 1 ≤ Nat.sqrt (s * t - 1) := Nat.le_sqrt.mpr (by simpa [sq] using hKm1_sq)
    omega
  have hkm1_lt : (k - 1) ^ 2 < s * t := by
    have hsq : (k - 1) * (k - 1) ≤ s * t - 1 := by simpa [k] using Nat.sqrt_le (s * t - 1)
    have hst_pos : 1 ≤ s * t := by nlinarith
    rw [sq]; omega
  have hst_le_k2 : s * t ≤ k ^ 2 := by
    have hlt : s * t - 1 < k * k := by simpa [k] using Nat.lt_succ_sqrt (s * t - 1)
    rw [sq]; omega
  have h1_Rst : 1 ≤ cliqueRamsey s t :=
    (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hs1 (hs1.trans hst))
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK2.trans hKk
    linarith
  have hsqrt_ge : (k : ℝ) - 1 ≤ Real.sqrt ((s : ℝ) * (t : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hk1]; exact_mod_cast hkm1_lt.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (cliqueRamsey s t : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast h1_Rst)
  have hlog_le : Real.logb 2 (cliqueRamsey s t : ℝ) ≤ Real.logb 2 (cliqueRamsey k k : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1_Rst)
      (by exact_mod_cast hconj.cliqueRamsey_le hst_le_k2)
  have hk_bound : Real.logb 2 (cliqueRamsey k k : ℝ) ≤ D' * (k : ℝ) :=
    ((div_lt_iff₀ hk_pos).mp (hK₀ k (hKK₀.trans hKk))).le
  have herr_bound : D' / ((k : ℝ) - 1) ≤ ε / 2 := by
    have hkK1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKK₁.trans hKk
    have hdiv : 2 * D' / ε ≤ (k : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hkm1_pos]; rw [div_le_iff₀ hε] at hdiv; linarith
  calc Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ))
      ≤ Real.logb 2 (cliqueRamsey s t : ℝ) / ((k : ℝ) - 1) :=
        div_le_div_of_nonneg_left hlog_nonneg hkm1_pos hsqrt_ge
    _ ≤ (D' * (k : ℝ)) / ((k : ℝ) - 1) := by gcongr; exact hlog_le.trans hk_bound
    _ = D' + D' / ((k : ℝ) - 1) := by field_simp [hkm1_pos.ne']; ring
    _ ≤ D + ε := by linarith [hD'_def, herr_bound]

end FactSection

/-! ### 2. Erdős's Greedy Coloring Lemma -/

section GreedyColoring

/-- **Erdős's greedy coloring bound (induced-subgraph form)**: if every induced subgraph of a
finite graph `G` on at least `m₀` vertices has independence number at least `r > 0`, then
`χ(G) ≤ |V| / r + m₀`. -/
theorem chromaticNumber_le_div_add_of_forall_induce_indepNum
    {V : Type*} [Finite V] (G : SimpleGraph V) (m₀ : ℕ) {r : ℝ} (hr : 0 < r)
    (hα : ∀ S : Set V, m₀ ≤ S.ncard → r ≤ ((G.induce S).indepNum : ℝ)) :
    (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) / r + (m₀ : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hstrong : ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ((G.induce (U : Set V)).chromaticNumber.toNat : ℝ) ≤ (U.card : ℝ) / r + (m₀ : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU
      rcases le_or_gt U.card m₀ with hle | hgt
      · have hcard : ((G.induce (U : Set V)).chromaticNumber.toNat : ℝ) ≤ (U.card : ℝ) := by
          have h1 := chromaticNumber_toNat_le_card (G.induce (U : Set V))
          exact_mod_cast h1.trans_eq (by simp : Nat.card (U : Set V) = U.card)
        have hm0 : (U.card : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hle
        linarith [div_nonneg (Nat.cast_nonneg U.card) hr.le]
      · have hr_le : r ≤ ((G.induce (U : Set V)).indepNum : ℝ) :=
          hα (U : Set V) (by rw [Set.ncard_coe_finset]; exact hgt.le)
        have hind_pos : 1 ≤ (G.induce (U : Set V)).indepNum := by
          by_contra! h0
          have hzero : (G.induce (U : Set V)).indepNum = 0 := by omega
          rw [hzero, Nat.cast_zero] at hr_le; linarith
        obtain ⟨I', hI'⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
        let I : Finset V := I'.map (Function.Embedding.subtype _)
        have hIU : I ⊆ U := fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
        have hI_card : I.card = (G.induce (U : Set V)).indepNum := by
          rw [Finset.card_map, hI'.card_eq]
        have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
          obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
          exact hI'.isIndepSet hx' hy' (fun h ↦ hxy.ne (congrArg Subtype.val h)) hxy
        let U' : Finset V := U \ I
        have hsub : U'.card + I.card = U.card := Finset.card_sdiff_add_card_eq_card hIU
        have hIH := ih U'.card (by omega) U' rfl
        let k : ℕ := (G.induce (U' : Set V)).chromaticNumber.toNat
        have hcol' : (G.induce (U' : Set V)).Colorable k := by
          rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_toNat_eq]
        obtain ⟨c'⟩ := hcol'
        let f : ↥(U : Set V) → Fin (k + 1) := fun x ↦
          if hx : (x : V) ∈ I then 0
          else (c' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).succ
        have hf_valid : ∀ {x y : ↥(U : Set V)}, (G.induce (U : Set V)).Adj x y → f x ≠ f y := by
          intro x y hxy; dsimp only [f]
          by_cases hx : (x : V) ∈ I <;> by_cases hy : (y : V) ∈ I
          · exact (hI_indep x.1 hx y.1 hy hxy).elim
          · simp only [hx, hy, ↓reduceDIte]; exact (Fin.succ_ne_zero _).symm
          · simp only [hx, hy, ↓reduceDIte]; exact Fin.succ_ne_zero _
          · simp only [hx, hy, ↓reduceDIte]
            intro heq
            exact c'.valid (v := ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
              (w := ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩) hxy (Fin.succ_inj.mp heq)
        have hchi_le : (G.induce (U : Set V)).chromaticNumber.toNat ≤ k + 1 := by
          have hle : (G.induce (U : Set V)).chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) :=
            SimpleGraph.chromaticNumber_le_iff_colorable.mpr ⟨SimpleGraph.Coloring.mk f hf_valid⟩
          rw [← chromaticNumber_toNat_eq] at hle; exact Nat.cast_le.mp hle
        have h1_le_div : (1 : ℝ) ≤ (I.card : ℝ) / r := by rwa [le_div_iff₀ hr, one_mul, hI_card]
        have hsum_cast : (U'.card : ℝ) + (I.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hsub
        calc ((G.induce (U : Set V)).chromaticNumber.toNat : ℝ)
            ≤ (k : ℝ) + 1 := by exact_mod_cast hchi_le
          _ ≤ ((U'.card : ℝ) / r + (m₀ : ℝ)) + (I.card : ℝ) / r := by linarith
          _ = (U.card : ℝ) / r + (m₀ : ℝ) := by rw [← hsum_cast]; ring
  have htop := hstrong (Finset.univ : Finset V).card Finset.univ rfl
  let e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩, invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp }
  have hchi : G.chromaticNumber = (G.induce ((Finset.univ : Finset V) : Set V)).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)
  rw [hchi]; simpa [Nat.card_eq_fintype_card] using htop

/-- **Erdős's greedy coloring bound (general subgraph form)**: if every subgraph `G'` of a finite
graph `G` with at least `m₀` vertices has independence number at least `r > 0`, then
`χ(G) ≤ |V| / r + m₀`. -/
theorem chromaticNumber_le_div_add_of_forall_subgraph_indepNum
    {V : Type*} [Finite V] (G : SimpleGraph V) (m₀ : ℕ) {r : ℝ} (hr : 0 < r)
    (hα : ∀ G' : G.Subgraph, m₀ ≤ G'.verts.ncard → r ≤ (G'.coe.indepNum : ℝ)) :
    (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card V : ℝ) / r + (m₀ : ℝ) := by
  refine chromaticNumber_le_div_add_of_forall_induce_indepNum G m₀ hr fun S hS ↦ ?_
  let G' : G.Subgraph := (⊤ : G.Subgraph).induce S
  let e : G'.coe ≃g G.induce S :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1 ∈ S := a.2; have hb : b.1 ∈ S := b.2; simp [G', ha, hb] }
  rw [← SimpleGraph.indepNum_congr e]
  exact hα G' (by simpa [G'] using hS)

end GreedyColoring

/-! ### 3. Asymptotic Upper Bound `limsup g(n) ≤ M ^ 2` -/

section UpperBound

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : k.factorial * n.choose k ≤ k.factorial * n ^ k := by
    calc k.factorial * n.choose k
        = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      _ = 1 * n ^ k := (one_mul _).symm
      _ ≤ k.factorial * n ^ k := Nat.mul_le_mul_right _ (Nat.factorial_pos k)
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos k)

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma logb_two_pow_le_two_mul {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    Real.logb 2 (u ^ k) ≤ 2 * (k : ℝ) * u := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hlog_pow : 0 ≤ Real.log (u ^ k) := Real.log_nonneg (one_le_pow₀ hu)
  rw [Real.logb, Real.log_pow]
  calc ((k : ℝ) * Real.log u) / Real.log 2
      ≤ ((k : ℝ) * Real.log u) / ((1 : ℝ) / 2) := by
        rw [← Real.log_pow]
        exact div_le_div_of_nonneg_left hlog_pow (by norm_num) half_le_log_two
    _ = 2 * ((k : ℝ) * Real.log u) := by ring
    _ ≤ 2 * ((k : ℝ) * u) := by gcongr
    _ = 2 * (k : ℝ) * u := by ring

private lemma exists_eighth_root_logb_le {B x : ℝ} (hB : 1 ≤ B) (hx : B ^ 8 ≤ x) :
    ∃ q : ℝ, 1 ≤ q ∧ B ≤ q ∧ q ^ 8 = x ∧ q ^ 4 = Real.sqrt x ∧ Real.logb 2 x ≤ 16 * q := by
  have hx1 : 1 ≤ x := (one_le_pow₀ hB).trans hx
  let q := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1))
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (zero_le_one.trans hx1)
  have h2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : q ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = Real.sqrt x := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Real.sqrt x := by rw [h3, h2]
  have hq8 : q ^ 8 = x := by
    calc q ^ 8 = (q ^ 4) ^ 2 := by ring
      _ = x := by rw [hq4, h1]
  have hBq : B ≤ q :=
    (pow_le_pow_iff_left₀ (zero_le_one.trans hB) (zero_le_one.trans hq1) (by norm_num)).mp
      (hq8 ▸ hx)
  have hlog : Real.logb 2 x ≤ 16 * q := by
    have h := logb_two_pow_le_two_mul hq1 8
    rw [hq8] at h; norm_num at h; exact h
  exact ⟨q, hq1, hBq, hq8, hq4, hlog⟩

private lemma natCast_le_logb_of_two_pow_le {k n : ℕ} (h : 2 ^ k ≤ n) :
    (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h2pow : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h
  calc (k : ℝ) = (k : ℝ) * Real.logb 2 2 := by
        rw [Real.logb_self_eq_one (by norm_num), mul_one]
    _ = Real.logb 2 ((2 : ℝ) ^ k) := (Real.logb_pow 2 2 k).symm
    _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow

/-- Every finite simple graph `H` on vertex type `W` satisfies
`Nat.card W < cliqueRamsey (H.cliqueNum + 1) (H.indepNum + 1)`, since `H` defines a two-coloring
of the edges of the complete graph on `W` containing neither a clique of size `ω(H) + 1` nor an
independent set of size `α(H) + 1`. -/
theorem lt_cliqueRamsey_cliqueNum_succ_indepNum_succ {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    Nat.card W < cliqueRamsey (H.cliqueNum + 1) (H.indepNum + 1) := by
  classical
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let H' : SimpleGraph (Fin (Nat.card W)) := H.comap eW.symm.toEmbedding
  let eIso : H ≃g H' := { toEquiv := eW, map_rel_iff' := fun {a b} ↦ by simp [H'] }
  rw [SimpleGraph.cliqueNum_congr eIso, SimpleGraph.indepNum_congr eIso, cliqueRamsey_comm,
    lt_cliqueRamsey_iff, isEdgeRamsey₂_iff]
  intro hR
  rcases hR H'.toTopEdgeLabeling with h0 | h1
  · rw [H'.toTopEdgeLabeling_labelGraph_compl] at h0
    obtain ⟨f⟩ := h0
    let s : Finset (Fin (Nat.card W)) := Finset.univ.map ⟨f, f.injective⟩
    have hs : H'ᶜ.IsClique (s : Set (Fin (Nat.card W))) := fun x hx y hy hxy ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
      exact f.toHom.map_adj (fun hij ↦ hxy (congrArg f hij))
    have hle : H'.indepNum + 1 ≤ H'.indepNum := by
      calc H'.indepNum + 1 = s.card := by simp [s]
        _ ≤ H'ᶜ.cliqueNum := hs.card_le_cliqueNum
        _ = H'.indepNum := H'.cliqueNum_compl
    omega
  · rw [H'.toTopEdgeLabeling_labelGraph] at h1
    obtain ⟨g⟩ := h1
    let s : Finset (Fin (Nat.card W)) := Finset.univ.map ⟨g, g.injective⟩
    have hs : H'.IsClique (s : Set (Fin (Nat.card W))) := fun x hx y hy hxy ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
      exact g.toHom.map_adj (fun hij ↦ hxy (congrArg g hij))
    have hle : H'.cliqueNum + 1 ≤ H'.cliqueNum :=
      (by simp [s] : H'.cliqueNum + 1 = s.card).trans_le hs.card_le_cliqueNum
    omega

/-- Asymptotic logarithmic Ramsey upper bound: for every `η > 0`, eventually for all sufficiently
large `m : ℕ`, whenever `1 ≤ s ≤ t` and `m < cliqueRamsey (s + 1) (t + 1)`, one has
`Real.logb 2 m ≤ (offDiagRamseyLimSup + η) * Real.sqrt (s * t)`. -/
theorem eventually_logb_le_mul_sqrt_of_lt_cliqueRamsey {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ ⦃s t : ℕ⦄, 1 ≤ s → s ≤ t →
      m < cliqueRamsey (s + 1) (t + 1) →
        Real.logb 2 (m : ℝ) ≤ (offDiagRamseyLimSup + η) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
  set M : ℝ := offDiagRamseyLimSup with hM_def
  have hM_nonneg : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans half_le_offDiagRamseyLimSup
  have hMη2_pos : 0 < M + η / 2 := by linarith
  have hevM : ∀ᶠ u : ℕ in atTop, offDiagRamseyMaxRatio u < M + η / 2 := by
    have hlt : Filter.limsup offDiagRamseyMaxRatio atTop < M + η / 2 := by
      rw [← offDiagRamseyLimSup_def, ← hM_def]; linarith
    exact Filter.eventually_lt_of_limsup_lt hlt isBoundedUnder_le_offDiagRamseyMaxRatio
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hevM
  obtain ⟨S₀, hS₀⟩ := exists_nat_ge (max 1 (2 * (M + η / 2) / η))
  have hS₀_ge1 : 1 ≤ S₀ := by
    exact_mod_cast (le_max_left 1 (2 * (M + η / 2) / η)).trans hS₀
  set B₁ : ℝ := max 2 (128 / η)
  obtain ⟨T₂, hT₂⟩ := exists_nat_ge (B₁ ^ 8)
  set T₀ : ℕ := max 2 (max T₁ (max T₂ (2 ^ S₀)))
  have hT₀_ge2 : 2 ≤ T₀ := le_max_left _ _
  have hT₀_T₁ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_T₂ : T₂ ≤ T₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_S₀ : 2 ^ S₀ ≤ T₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (4 ^ T₀)] with m hm s t hs hst hlt_R
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.one_le_pow T₀ 4 (by norm_num)).trans hm
  have ht_ge : T₀ ≤ t := by
    have h4lt : 4 ^ T₀ < 4 ^ (t + 1) :=
      hm.trans_lt (hlt_R.trans_le ((cliqueRamsey_mono (Nat.add_le_add_right hst 1) le_rfl).trans
        (cliqueRamsey_diag_le_four_pow (t + 1))))
    have hlt_exp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h4lt
    omega
  have ht2 : 2 ≤ t := hT₀_ge2.trans ht_ge
  rcases lt_or_ge (s : ℝ) (Real.logb 2 (t : ℝ)) with hcase1 | hcase2
  · have hm_le_pow : (m : ℝ) ≤ (2 * (t : ℝ)) ^ s := by
      have hnat : m ≤ (2 * t) ^ s := by
        calc m ≤ cliqueRamsey (s + 1) (t + 1) := hlt_R.le
          _ ≤ (s + 1 + (t + 1) - 2).choose (s + 1 - 1) :=
            cliqueRamsey_le_choose (by omega) (by omega)
          _ = (s + t).choose s := by
            rw [show s + 1 + (t + 1) - 2 = s + t by omega, show s + 1 - 1 = s by omega]
          _ ≤ (s + t) ^ s := choose_le_pow_self (s + t) s
          _ ≤ (2 * t) ^ s := Nat.pow_le_pow_left (by omega) s
      exact_mod_cast hnat
    have hlog_m : Real.logb 2 (m : ℝ) ≤ (s : ℝ) * (1 + Real.logb 2 (t : ℝ)) := by
      calc Real.logb 2 (m : ℝ)
          ≤ Real.logb 2 ((2 * (t : ℝ)) ^ s) :=
            Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le_pow
        _ = (s : ℝ) * (1 + Real.logb 2 (t : ℝ)) := by
            rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
              Real.logb_self_eq_one (by norm_num)]
    obtain ⟨q, hq1, hB₁_le_q, _, hq4, hlogt_le⟩ :=
      exists_eighth_root_logb_le (B := B₁) (x := (t : ℝ))
        ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
        (hT₂.trans (by exact_mod_cast hT₀_T₂.trans ht_ge))
    have h128_le : 128 ≤ η * q := by
      linarith [(div_le_iff₀ hη).mp ((le_max_right 2 (128 / η)).trans hB₁_le_q)]
    have h1_le_logt : 1 ≤ Real.logb 2 (t : ℝ) := by
      simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (by exact_mod_cast ht2 : (2 : ℝ) ≤ (t : ℝ))
    have hsqrts_le : Real.sqrt (s : ℝ) ≤ 4 * q :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hprod_le :
        Real.sqrt (s : ℝ) * (1 + Real.logb 2 (t : ℝ)) ≤ (M + η) * Real.sqrt (t : ℝ) := by
      calc Real.sqrt (s : ℝ) * (1 + Real.logb 2 (t : ℝ))
          ≤ (4 * q) * (32 * q) := mul_le_mul hsqrts_le (by linarith) (by linarith) (by positivity)
        _ = 128 * q ^ 2 := by ring
        _ ≤ (η * q) * q ^ 2 := by gcongr
        _ = η * q ^ 3 := by ring
        _ ≤ η * q ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by norm_num)) hη.le
        _ ≤ (M + η) * Real.sqrt (t : ℝ) := by
            rw [hq4]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc Real.logb 2 (m : ℝ)
        ≤ Real.sqrt (s : ℝ) * (Real.sqrt (s : ℝ) * (1 + Real.logb 2 (t : ℝ))) := by
          rwa [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg s)]
      _ ≤ Real.sqrt (s : ℝ) * ((M + η) * Real.sqrt (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.sqrt_nonneg _)
      _ = (M + η) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg s)]; ring
  · have hs_ge_S₀ : (S₀ : ℝ) ≤ (s : ℝ) :=
      (natCast_le_logb_of_two_pow_le (hT₀_S₀.trans ht_ge)).trans hcase2
    have hS₀_pos : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast hS₀_ge1
    have hsqrt1_pos : 0 < Real.sqrt (((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlogR_le : Real.logb 2 (cliqueRamsey (s + 1) (t + 1) : ℝ) ≤
        (M + η / 2) * Real.sqrt (((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
      (div_le_iff₀ hsqrt1_pos).mp
        ((div_sqrt_le_offDiagRamseyMaxRatio (by omega) (by omega)).trans
          (hT₁ (t + 1) (by omega)).le)
    have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) * (1 + 1 / (S₀ : ℝ)) := by
      have h1 : 1 ≤ (s : ℝ) / (S₀ : ℝ) := (one_le_div hS₀_pos).mpr hs_ge_S₀
      push_cast
      linarith [show (s : ℝ) * (1 + 1 / (S₀ : ℝ)) = (s : ℝ) + (s : ℝ) / (S₀ : ℝ) by ring]
    have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (t : ℝ) * (1 + 1 / (S₀ : ℝ)) := by
      have h1 : 1 ≤ (t : ℝ) / (S₀ : ℝ) :=
        (one_le_div hS₀_pos).mpr (hs_ge_S₀.trans (by exact_mod_cast hst))
      push_cast
      linarith [show (t : ℝ) * (1 + 1 / (S₀ : ℝ)) = (t : ℝ) + (t : ℝ) / (S₀ : ℝ) by ring]
    have hsqrt_step : Real.sqrt (((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ)) := by
      have hmul : ((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
          ((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ)) ^ 2 := by
        calc ((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)
            ≤ ((s : ℝ) * (1 + 1 / (S₀ : ℝ))) * ((t : ℝ) * (1 + 1 / (S₀ : ℝ))) :=
              mul_le_mul hs1_le ht1_le (by positivity) (by positivity)
          _ = ((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ)) ^ 2 := by ring
      calc Real.sqrt (((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ))
          ≤ Real.sqrt (((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt ((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hfactor_le : (M + η / 2) * (1 + 1 / (S₀ : ℝ)) ≤ M + η := by
      have hS₀_bound : 2 * (M + η / 2) / η ≤ (S₀ : ℝ) := (le_max_right _ _).trans hS₀
      have hdiv : (M + η / 2) / (S₀ : ℝ) ≤ η / 2 := by
        rw [div_le_iff₀ hS₀_pos]; rw [div_le_iff₀ hη] at hS₀_bound; linarith
      linarith [show (M + η / 2) * (1 + 1 / (S₀ : ℝ)) = M + η / 2 + (M + η / 2) / (S₀ : ℝ) by
        ring]
    calc Real.logb 2 (m : ℝ)
        ≤ (M + η / 2) * Real.sqrt (((s + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
          (Real.logb_le_logb_of_le (by norm_num) hm_pos (by exact_mod_cast hlt_R.le)).trans hlogR_le
      _ ≤ (M + η / 2) * (Real.sqrt ((s : ℝ) * (t : ℝ)) * (1 + 1 / (S₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_step hMη2_pos.le
      _ = ((M + η / 2) * (1 + 1 / (S₀ : ℝ))) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by ring
      _ ≤ (M + η) * Real.sqrt ((s : ℝ) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hfactor_le (Real.sqrt_nonneg _)

private lemma eventually_logb_le_mul_sqrt_of_lt_cliqueRamsey_symm {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ ⦃s t : ℕ⦄, 1 ≤ s → 1 ≤ t →
      m < cliqueRamsey (s + 1) (t + 1) →
        Real.logb 2 (m : ℝ) ≤ (offDiagRamseyLimSup + η) * Real.sqrt ((s : ℝ) * (t : ℝ)) := by
  filter_upwards [eventually_logb_le_mul_sqrt_of_lt_cliqueRamsey hη] with m hm s t hs ht hlt
  rcases le_total s t with hst | hts
  · exact hm hs hst hlt
  · rw [cliqueRamsey_comm] at hlt; rw [mul_comm (s : ℝ) (t : ℝ)]; exact hm ht hts hlt

private lemma indepNum_induce_ge_of_ramsey_bound {n m : ℕ} (hm2 : 2 ≤ m) {C : ℝ} (hC : 0 < C)
    (hram : ∀ ⦃s t : ℕ⦄, 1 ≤ s → 1 ≤ t → m < cliqueRamsey (s + 1) (t + 1) →
      Real.logb 2 (m : ℝ) ≤ C * Real.sqrt ((s : ℝ) * (t : ℝ)))
    (G : SimpleGraph (Fin n)) (hω : 1 ≤ G.cliqueNum) {S : Set (Fin n)} (hS : m ≤ S.ncard) :
    (Real.logb 2 (m : ℝ)) ^ 2 / (C ^ 2 * (G.cliqueNum : ℝ)) ≤ ((G.induce S).indepNum : ℝ) := by
  classical
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  obtain ⟨F₀, hF₀S, hF₀_card⟩ :=
    Finset.exists_subset_card_eq (by simpa [Set.ncard_eq_toFinset_card'] using hS)
  let S₀ : Set (Fin n) := (F₀ : Set (Fin n))
  have hS₀_sub : S₀ ⊆ S := fun x hx ↦ (Finset.mem_filter.mp (hF₀S hx)).2
  have hS₀_card : Nat.card S₀ = m := by simp [S₀, hF₀_card]
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < F₀.card)
  have _ : Nonempty S₀ := ⟨⟨v₀, hv₀⟩⟩
  let H : SimpleGraph S₀ := G.induce S₀
  have hH_ind_pos : 1 ≤ H.indepNum := H.cliqueNum_compl ▸ one_le_cliqueNum Hᶜ
  have hlt_H : m < cliqueRamsey (H.cliqueNum + 1) (H.indepNum + 1) := by
    rw [← hS₀_card]; exact lt_cliqueRamsey_cliqueNum_succ_indepNum_succ H
  have hsq_H : (Real.logb 2 (m : ℝ)) ^ 2 ≤ C ^ 2 * ((H.cliqueNum : ℝ) * (H.indepNum : ℝ)) := by
    have h := pow_le_pow_left₀ hlogm_nn (hram (one_le_cliqueNum H) hH_ind_pos hlt_H) 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
  let emb : H ↪g G.induce S :=
    { toFun := fun x ↦ ⟨x.1, hS₀_sub x.2⟩
      inj' := fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : ↥S → Fin n) hxy)
      map_rel_iff' := Iff.rfl }
  have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast hω
  rw [div_le_iff₀ (by positivity : 0 < C ^ 2 * (G.cliqueNum : ℝ))]
  have hmono : (H.cliqueNum : ℝ) * (H.indepNum : ℝ) ≤
      (G.cliqueNum : ℝ) * ((G.induce S).indepNum : ℝ) :=
    mul_le_mul (by exact_mod_cast G.cliqueNum_induce_le S₀)
      (by exact_mod_cast emb.indepNum_le) (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg C)]

/-- For every `ε > 0`, eventually `normalizedMaxRatio n ≤ offDiagRamseyLimSup ^ 2 + ε`. -/
theorem eventually_normalizedMaxRatio_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalizedMaxRatio n ≤ offDiagRamseyLimSup ^ 2 + ε := by
  set M : ℝ := offDiagRamseyLimSup
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) half_le_offDiagRamseyLimSup
  set η' : ℝ := min 1 (ε / (4 * M + 2))
  have hη'_pos : 0 < η' := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη'_le1 : η' ≤ 1 := min_le_left _ _
  have hMη'_sq : (M + η') ^ 2 ≤ M ^ 2 + ε / 2 := by
    have hmul : (4 * M + 2) * η' ≤ ε := by
      have hle : η' ≤ ε / (4 * M + 2) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity : 0 < 4 * M + 2), mul_comm] at hle
    nlinarith
  set η : ℝ := η' / 2
  have hη_pos : 0 < η := half_pos hη'_pos
  have hMη_pos : 0 < M + η := by positivity
  have hMη'_pos : 0 < M + η' := by positivity
  set δ : ℝ := η / (M + η')
  have hδ_pos : 0 < δ := div_pos hη_pos hMη'_pos
  have h1subδ : 1 - δ = (M + η) / (M + η') := by
    simp only [δ, η]; field_simp [hMη'_pos.ne']; ring
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp (eventually_logb_le_mul_sqrt_of_lt_cliqueRamsey_symm hη_pos)
  set M₁ : ℕ := max 2 M₀
  obtain ⟨K_L, hK_L⟩ := exists_nat_ge (max 4 (max (4 / ε) ((12 / δ) ^ 2)))
  have hK_L_ge4 : 4 ≤ K_L := by exact_mod_cast (le_max_left 4 _).trans hK_L
  set B_q : ℝ := max 2 (max (4096 * (M₁ : ℝ)) (1024 / ε))
  obtain ⟨N_q, hN_q⟩ := exists_nat_ge (B_q ^ 8)
  filter_upwards [eventually_ge_atTop (max (2 ^ K_L) N_q)] with n hn
  have hn_pow : 2 ^ K_L ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n :=
    ((by norm_num : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by norm_num) hK_L_ge4)).trans hn_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set L_n : ℝ := Real.logb 2 (n : ℝ)
  have hKL_le_Ln : (K_L : ℝ) ≤ L_n := natCast_le_logb_of_two_pow_le hn_pow
  have hLn_ge4 : 4 ≤ L_n := (le_max_left _ _).trans (hK_L.trans hKL_le_Ln)
  have hLn_pos : 0 < L_n := by linarith
  obtain ⟨q, hq1, hBq_le_q, hq8, _, hLn_le_16q⟩ :=
    exists_eighth_root_logb_le (B := B_q) (x := (n : ℝ))
      ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      (hN_q.trans (by exact_mod_cast (le_max_right _ _).trans hn))
  set m : ℕ := Nat.ceil ((n : ℝ) / L_n ^ 3)
  have hm_lb : (n : ℝ) / L_n ^ 3 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ub : (m : ℝ) ≤ (n : ℝ) / L_n ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hM₁_le_m : M₁ ≤ m := by
    have h4096 : 4096 * (M₁ : ℝ) ≤ q :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hBq_le_q)
    have hM₁_real : (M₁ : ℝ) ≤ (n : ℝ) / L_n ^ 3 := by
      rw [le_div_iff₀ (by positivity : 0 < L_n ^ 3)]
      calc (M₁ : ℝ) * L_n ^ 3 ≤ (M₁ : ℝ) * (16 * q) ^ 3 := by gcongr
        _ = (4096 * (M₁ : ℝ)) * q ^ 3 := by ring
        _ ≤ q * q ^ 3 := by gcongr
        _ = q ^ 4 := by ring
        _ ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
        _ = (n : ℝ) := hq8
    exact_mod_cast hM₁_real.trans hm_lb
  have hm_ge2 : 2 ≤ m := (le_max_left 2 M₀).trans hM₁_le_m
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hm_ge2)
  have hterm1 : (M + η) ^ 2 * (L_n ^ 2 / (Real.logb 2 (m : ℝ)) ^ 2) ≤ M ^ 2 + ε / 2 := by
    have hlog_div : L_n - 3 * Real.logb 2 L_n ≤ Real.logb 2 (m : ℝ) := by
      calc L_n - 3 * Real.logb 2 L_n
          = Real.logb 2 ((n : ℝ) / L_n ^ 3) := by
            rw [Real.logb_div hn_pos.ne' (by positivity), Real.logb_pow]; push_cast; rfl
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hm_lb
    have hlogLn_le : Real.logb 2 L_n ≤ 4 * Real.sqrt L_n := by
      have h := logb_two_pow_le_two_mul (Real.one_le_sqrt.mpr (by linarith : 1 ≤ L_n)) 2
      rw [Real.sq_sqrt hLn_pos.le] at h; norm_num at h; exact h
    have h12_sqrt : 12 * Real.sqrt L_n ≤ δ * L_n := by
      have hsq : (12 / δ) ^ 2 ≤ L_n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (hK_L.trans hKL_le_Ln)
      have h12_le : 12 ≤ δ * Real.sqrt L_n :=
        by linarith [(div_le_iff₀ hδ_pos).mp (Real.le_sqrt_of_sq_le hsq)]
      have hmul := mul_le_mul_of_nonneg_right h12_le (Real.sqrt_nonneg L_n)
      rwa [mul_assoc, Real.mul_self_sqrt hLn_pos.le] at hmul
    have h1sub : (1 - δ) * L_n ≤ Real.logb 2 (m : ℝ) := by nlinarith
    rw [h1subδ, div_mul_eq_mul_div, div_le_iff₀ hMη'_pos] at h1sub
    have hsq := pow_le_pow_left₀ (by positivity) h1sub 2
    rw [mul_pow, mul_pow, mul_comm ((Real.logb 2 (m : ℝ)) ^ 2)] at hsq
    have hdiv : (M + η) ^ 2 * (L_n ^ 2 / (Real.logb 2 (m : ℝ)) ^ 2) ≤ (M + η') ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hlogm_pos)]; exact hsq
    exact hdiv.trans hMη'_sq
  have hterm2 : L_n ^ 2 / (n : ℝ) * (m : ℝ) ≤ ε / 2 := by
    have hinv_Ln : 1 / L_n ≤ ε / 4 := by
      have h4ε : 4 / ε ≤ L_n :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (hK_L.trans hKL_le_Ln)
      rw [div_le_iff₀ hLn_pos]; rw [div_le_iff₀ hε] at h4ε; linarith
    have hLn2_div_n : L_n ^ 2 / (n : ℝ) ≤ ε / 4 := by
      have h1024 : 1024 / ε ≤ q :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hBq_le_q)
      have h256 : 256 ≤ (ε / 4) * q := by rw [div_le_iff₀ hε] at h1024; linarith
      rw [div_le_iff₀ hn_pos]
      calc L_n ^ 2 ≤ (16 * q) ^ 2 := pow_le_pow_left₀ hLn_pos.le hLn_le_16q 2
        _ = 256 * q ^ 2 := by ring
        _ ≤ ((ε / 4) * q) * q ^ 2 := by gcongr
        _ = (ε / 4) * q ^ 3 := by ring
        _ ≤ (ε / 4) * q ^ 8 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by norm_num)) (by positivity)
        _ = (ε / 4) * (n : ℝ) := by rw [hq8]
    calc L_n ^ 2 / (n : ℝ) * (m : ℝ)
        ≤ L_n ^ 2 / (n : ℝ) * ((n : ℝ) / L_n ^ 3 + 1) := by gcongr
      _ = 1 / L_n + L_n ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne', hLn_pos.ne']
      _ ≤ ε / 2 := by linarith
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [normalizedMaxRatio_def]
  have hmax_le : maxChiOmegaRatio n ≤ (M ^ 2 + ε) * (n : ℝ) / L_n ^ 2 := by
    rw [maxChiOmegaRatio_le_iff]
    intro G
    have hω_nat : 1 ≤ G.cliqueNum := one_le_cliqueNum G
    have hω_ge1 : (1 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hω_nat
    have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := zero_lt_one.trans_le hω_ge1
    set r : ℝ := (Real.logb 2 (m : ℝ)) ^ 2 / ((M + η) ^ 2 * (G.cliqueNum : ℝ))
    have hchi_le := chromaticNumber_le_div_add_of_forall_induce_indepNum G m (by positivity : 0 < r)
      fun S hS ↦ indepNum_induce_ge_of_ramsey_bound hm_ge2 hMη_pos
        (hM₀ m ((le_max_right 2 M₀).trans hM₁_le_m)) G hω_nat hS
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hchi_le
    have hnorm_G :
        L_n ^ 2 / (n : ℝ) * ((G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) ≤ M ^ 2 + ε := by
      calc L_n ^ 2 / (n : ℝ) * ((G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ))
          ≤ L_n ^ 2 / (n : ℝ) * (((n : ℝ) / r + (m : ℝ)) / (G.cliqueNum : ℝ)) := by gcongr
        _ = (M + η) ^ 2 * (L_n ^ 2 / (Real.logb 2 (m : ℝ)) ^ 2) +
              L_n ^ 2 / (n : ℝ) * ((m : ℝ) / (G.cliqueNum : ℝ)) := by
            simp only [r]; field_simp [hn_pos.ne', hlogm_pos.ne', hMη_pos.ne', hω_pos.ne']
        _ ≤ (M + η) ^ 2 * (L_n ^ 2 / (Real.logb 2 (m : ℝ)) ^ 2) +
              L_n ^ 2 / (n : ℝ) * (m : ℝ) := by
            gcongr; exact div_le_self (Nat.cast_nonneg m) hω_ge1
        _ ≤ M ^ 2 + ε := by linarith
    rw [le_div_iff₀ (sq_pos_of_pos hLn_pos)]
    calc (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) * L_n ^ 2
        = (n : ℝ) * (L_n ^ 2 / (n : ℝ) *
            ((G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ))) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * (M ^ 2 + ε) := mul_le_mul_of_nonneg_left hnorm_G hn_pos.le
      _ = (M ^ 2 + ε) * (n : ℝ) := by ring
  calc L_n ^ 2 / (n : ℝ) * maxChiOmegaRatio n
      ≤ L_n ^ 2 / (n : ℝ) * ((M ^ 2 + ε) * (n : ℝ) / L_n ^ 2) := by gcongr
    _ = M ^ 2 + ε := by field_simp [hn_pos.ne', hLn_pos.ne']

/-- Boundedness above of `normalizedMaxRatio` at `atTop`. -/
theorem isBoundedUnder_le_normalizedMaxRatio :
    Filter.IsBoundedUnder (· ≤ ·) atTop normalizedMaxRatio :=
  Filter.isBoundedUnder_of_eventually_le (eventually_normalizedMaxRatio_le zero_lt_one)

/-- Coboundedness above (`≥` dual) of `normalizedMaxRatio` at `atTop`. -/
theorem isCoboundedUnder_ge_normalizedMaxRatio :
    Filter.IsCoboundedUnder (· ≥ ·) atTop normalizedMaxRatio :=
  isBoundedUnder_le_normalizedMaxRatio.isCobounded_flip

/-- Boundedness below (`≥`) of `normalizedMaxRatio` at `atTop`. -/
theorem isBoundedUnder_ge_normalizedMaxRatio :
    Filter.IsBoundedUnder (· ≥ ·) atTop normalizedMaxRatio :=
  Filter.isBoundedUnder_of ⟨0, normalizedMaxRatio_nonneg⟩

/-- Coboundedness below (`≤` dual) of `normalizedMaxRatio` at `atTop`. -/
theorem isCoboundedUnder_le_normalizedMaxRatio :
    Filter.IsCoboundedUnder (· ≤ ·) atTop normalizedMaxRatio :=
  isBoundedUnder_ge_normalizedMaxRatio.isCobounded_flip

/-- **Asymptotic upper bound on the normalized chromatic-to-clique ratio**:
`limsup_{n → ∞} g(n) ≤ M ^ 2`. -/
theorem limsup_normalizedMaxRatio_le :
    Filter.limsup normalizedMaxRatio atTop ≤ offDiagRamseyLimSup ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le isCoboundedUnder_le_normalizedMaxRatio
    (eventually_normalizedMaxRatio_le hε)

end UpperBound

end Papers.arxiv_2512_16062
