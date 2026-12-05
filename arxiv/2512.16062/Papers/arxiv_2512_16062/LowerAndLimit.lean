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

public import Papers.arxiv_2512_16062.RatioBounds

/-!
# Ramsey Asymptotic Lower Bounds, Conditional Limit, and Appendix A for `arXiv:2512.16062`

This module formalizes the chromatic-independence inequality, Ramsey witness extraction, the
asymptotic lower bounds `L ^ 2 ≤ liminf_{n → ∞} g(n)` and `M ^ 2 ≤ limsup_{n → ∞} g(n)`, the exact
evaluation `limsup_{n → ∞} g(n) = M ^ 2`, the conditional diagonal-to-ratio limit theorem
`g(n) → ℓ ^ 2` (`f(n) = (ℓ ^ 2 + o(1)) n / (log₂ n)^2`), and Appendix A on the Ramsey Diagonal
Conjectures of Igor Araujo, Rafael Filipe, and Rafael Miyazaki, *On the maximum ratio between
chromatic number and clique number* (`arXiv:2512.16062`), using standard Lean axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `natCard_le_chromaticNumber_toNat_mul_indepNum`, `div_indepNum_le_chromaticNumber_toNat`:
  color-class lower bound `|V| ≤ χ(G) α(G)` and real division form `|V| / α(G) ≤ χ(G)`.
- `exists_graph_cliqueNum_le_and_indepNum_le`,
  `logb_sq_div_le_normalizedMaxRatio_of_lt_cliqueRamsey`,
  `cliqueRamsey_lt_pred_cliqueRamsey_succ_succ`: Ramsey witness graph extraction, normalized ratio
  lower bound from `n < R(s + 1, t + 1)`, and strict step separation `R(s, t) < R(s + 1, t + 1) - 1`
  for `2 ≤ s` and `2 ≤ t`.
- `diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio`,
  `offDiagRamseyLimSup_sq_le_limsup_normalizedMaxRatio`,
  `liminf_and_limsup_normalizedMaxRatio_ge`, `limsup_normalizedMaxRatio_eq`: asymptotic lower
  bounds `L ^ 2 ≤ liminf g(n)` and `M ^ 2 ≤ limsup g(n)`, and exact identity
  `limsup g(n) = M ^ 2`.
- `tendsto_normalizedMaxRatio_of_tendsto`, `tendsto_maxChiOmegaRatio_div_of_tendsto`,
  `maxChiOmegaRatio_sub_isLittleO_of_tendsto`: under `SimpleGraph.WeakMultRamseyDiagonalConjecture`
  and `log₂ R(k, k) / k → ℓ`, `g(n) → ℓ ^ 2` and `f(n) = (ℓ ^ 2 + o(1)) n / (log₂ n)^2`.
- `mul_le_of_ordered_add_le`, `multRamseyDiagonalConjecture_imp_ramseyDiagonalConjecture`,
  `multRamseyDiagonalConjecture_imp_weakMultRamseyDiagonalConjecture`,
  `exists_strict_pos_mul_le_and_add_gt`, `not_forall_pos_add_le_of_mul_le`: Appendix A logical
  implications among the Ramsey Diagonal Conjectures and the strict positive counterexample
  `(3, 5, 6, 9)` to the converse arithmetic implication.

## Source correspondence

Corresponds to `maxratio.tex`:
- Section 1: `\eqref{limit1}` (lines 124–126), `\eqref{limit2}`
  (lines 136–138), `\label{conj:weak.mult.RDC}` (lines 141–146), and
  `\label{thm:diagonal_to_ratio}` (lines 150–155).
- Section 2: `\label{thm:lower}` (lines 191–197), deduction of
  `\label{thm:diagonal_to_ratio}` from `\label{thm:lower}`, and `\label{fact}`
  (line 228), and the proof of `\label{thm:lower}` including `\eqref{eq:bound.logn}` and
  `\eqref{eq:lower.bound.inf.g}` (lines 230–256).
- Appendix A: `\label{conj:RDC}` (lines 361–366),
  `\label{conj:mult.RDC}` (lines 372–377), and the implication discussion on line 379.

## Formalization Notes

In Appendix A (`maxratio.tex` line 379), the second sentence justifies the implication from
`\label{conj:mult.RDC}` (`SimpleGraph.MultRamseyDiagonalConjecture`) to `\label{conj:RDC}`
(`SimpleGraph.RamseyDiagonalConjecture`) by asserting that `s₁ ≤ s₂ ≤ t₂ ≤ t₁` and
`s₁ * t₁ ≤ s₂ * t₂` imply `s₁ + t₁ ≤ s₂ + t₂`. That arithmetic implication fails in general (for
example at `(s₁, s₂, t₂, t₁) = (3, 5, 6, 9)`, where `3 * 9 = 27 ≤ 30 = 5 * 6` while
`5 + 6 = 11 < 12 = 3 + 9`; see `exists_strict_pos_mul_le_and_add_gt` and
`not_forall_pos_add_le_of_mul_le`), whereas the stated conjecture implication holds via the
converse arithmetic inequality `s₁ + t₁ ≤ s₂ + t₂ → s₁ * t₁ ≤ s₂ * t₂` (`mul_le_of_ordered_add_le`
and `multRamseyDiagonalConjecture_imp_ramseyDiagonalConjecture`).
-/

public section

open Filter SimpleGraph Asymptotics

namespace Papers.arxiv_2512_16062

/-! ### 1. Chromatic-Independence Inequality and Ramsey Witness Extraction -/

section ChromaticAndWitnesses

/-- Every finite simple graph `G` on vertex type `V` satisfies
`Nat.card V ≤ G.chromaticNumber.toNat * G.indepNum`, since each color class in an optimal proper
vertex coloring is an independent set of size at most `α(G)`. -/
theorem natCard_le_chromaticNumber_toNat_mul_indepNum {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set k : ℕ := G.chromaticNumber.toNat
  have hcol : G.Colorable k := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, chromaticNumber_toNat_eq]
  obtain ⟨c⟩ := hcol
  have hfib : (Finset.univ : Finset V).card =
      ∑ i ∈ Finset.univ, {v ∈ (Finset.univ : Finset V) | c v = i}.card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  have hind : ∀ i : Fin k, {v ∈ (Finset.univ : Finset V) | c v = i}.card ≤ G.indepNum := by
    intro i
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun x hx y hy hxy hadj ↦ ?_
    have hcx : c x = i := (Finset.mem_filter.mp hx).2
    have hcy : c y = i := (Finset.mem_filter.mp hy).2
    exact c.valid hadj (hcx.trans hcy.symm)
  calc Nat.card V = (Finset.univ : Finset V).card := by simp [Nat.card_eq_fintype_card]
    _ = ∑ i ∈ Finset.univ, {v ∈ (Finset.univ : Finset V) | c v = i}.card := hfib
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin k)), G.indepNum := Finset.sum_le_sum fun i _ ↦ hind i
    _ = k * G.indepNum := by simp

/-- Real division form of the chromatic-independence lower bound on a finite nonempty graph:
`|V| / α(G) ≤ χ(G)`. -/
theorem div_indepNum_le_chromaticNumber_toNat {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    (Nat.card V : ℝ) / (G.indepNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hind_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    have h1 : 1 ≤ G.indepNum := G.cliqueNum_compl ▸ one_le_cliqueNum Gᶜ
    exact_mod_cast h1
  rw [div_le_iff₀ hind_pos]
  exact_mod_cast natCard_le_chromaticNumber_toNat_mul_indepNum G

private lemma cliqueNum_le_of_not_top_isContained {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hnot : ¬ (⊤ : SimpleGraph (Fin (k + 1))) ⊑ H) :
    H.cliqueNum ≤ k := by
  classical
  by_contra! hgt
  obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
  have hK_card : k + 1 ≤ K.card := hK.card_eq ▸ hgt
  obtain ⟨K₀, hK₀K, hK₀_card⟩ := Finset.exists_subset_card_eq hK_card
  have hK₀_clq : H.IsClique (K₀ : Set (Fin n)) := hK.isClique.subset (by exact_mod_cast hK₀K)
  let e : Fin (k + 1) ≃ K₀ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hK₀_card])
  refine hnot ⟨⟨⟨fun i ↦ (e i).1, fun {i j} hij ↦ ?_⟩,
    fun i j hij ↦ e.injective (Subtype.ext hij)⟩⟩
  exact hK₀_clq (e i).2 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq)))

/-- Whenever `n < cliqueRamsey (s + 1) (t + 1)`, there exists a simple graph `G` on `Fin n` with
clique number `ω(G) ≤ s` and independence number `α(G) ≤ t`. -/
theorem exists_graph_cliqueNum_le_and_indepNum_le {s t n : ℕ}
    (hn : n < cliqueRamsey (s + 1) (t + 1)) :
    ∃ G : SimpleGraph (Fin n), G.cliqueNum ≤ s ∧ G.indepNum ≤ t := by
  rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff] at hn
  simp only [not_forall, not_or] at hn
  obtain ⟨C, h0, h1⟩ := hn
  refine ⟨C.labelGraph 0, cliqueNum_le_of_not_top_isContained h0, ?_⟩
  rw [← SimpleGraph.cliqueNum_compl, ← SimpleGraph.TopEdgeLabeling.labelGraph_one_eq_compl C]
  exact cliqueNum_le_of_not_top_isContained h1

/-- If `1 ≤ n`, `1 ≤ s`, `1 ≤ t`, and `n < cliqueRamsey (s + 1) (t + 1)`, then
`(log₂ n)^2 / (s * t) ≤ normalizedMaxRatio n`. -/
theorem logb_sq_div_le_normalizedMaxRatio_of_lt_cliqueRamsey {s t n : ℕ}
    (hn1 : 1 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : n < cliqueRamsey (s + 1) (t + 1)) :
    (Real.logb 2 (n : ℝ)) ^ 2 / ((s : ℝ) * (t : ℝ)) ≤ normalizedMaxRatio n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨G, hclq, hind⟩ := exists_graph_cliqueNum_le_and_indepNum_le hn
  have hω1 : 1 ≤ G.cliqueNum := one_le_cliqueNum G
  have hα1 : 1 ≤ G.indepNum := G.cliqueNum_compl ▸ one_le_cliqueNum Gᶜ
  have hω_pos : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast hω1
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by exact_mod_cast hα1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_G : (n : ℝ) / ((s : ℝ) * (t : ℝ)) ≤ maxChiOmegaRatio n := by
    have hprod_le : (G.cliqueNum : ℝ) * (G.indepNum : ℝ) ≤ (s : ℝ) * (t : ℝ) :=
      mul_le_mul (by exact_mod_cast hclq) (by exact_mod_cast hind) (by positivity) (by positivity)
    have hchi := div_indepNum_le_chromaticNumber_toNat G
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hchi
    calc (n : ℝ) / ((s : ℝ) * (t : ℝ))
        ≤ (n : ℝ) / ((G.cliqueNum : ℝ) * (G.indepNum : ℝ)) :=
          div_le_div_of_nonneg_left hn_pos.le (mul_pos hω_pos hα_pos) hprod_le
      _ = ((n : ℝ) / (G.indepNum : ℝ)) / (G.cliqueNum : ℝ) := by ring
      _ ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by gcongr
      _ ≤ maxChiOmegaRatio n := chi_div_omega_le_maxChiOmegaRatio G
  rw [normalizedMaxRatio_def]
  calc (Real.logb 2 (n : ℝ)) ^ 2 / ((s : ℝ) * (t : ℝ))
      = (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) * ((n : ℝ) / ((s : ℝ) * (t : ℝ))) := by
        field_simp [hn_pos.ne']
    _ ≤ (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) * maxChiOmegaRatio n :=
        mul_le_mul_of_nonneg_left hdiv_G (by positivity)

/-- For all `2 ≤ s` and `2 ≤ t`, `cliqueRamsey s t < cliqueRamsey (s + 1) (t + 1) - 1`
(equivalently `cliqueRamsey s t + 2 ≤ cliqueRamsey (s + 1) (t + 1)`): adjoining two adjacent
vertices to an extremal `(s, t)`-Ramsey witness on `R(s, t) - 1` vertices, one universal to the
existing vertices and one isolated from them, increases both `ω` and `α` by at most `1`. -/
theorem cliqueRamsey_lt_pred_cliqueRamsey_succ_succ {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    cliqueRamsey s t < cliqueRamsey (s + 1) (t + 1) - 1 := by
  classical
  set R : ℕ := cliqueRamsey s t
  have hR2 : 2 ≤ R :=
    (cliqueRamsey_two_left (by decide : 1 ≤ 2)).symm.trans_le (cliqueRamsey_mono hs ht)
  have hlt0 : R - 1 < cliqueRamsey ((s - 1) + 1) ((t - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]; omega
  obtain ⟨G₀, hω₀, hα₀⟩ := exists_graph_cliqueNum_le_and_indepNum_le hlt0
  let adj : Fin (R - 1) ⊕ Bool → Fin (R - 1) ⊕ Bool → Prop
    | .inl x, .inl y => G₀.Adj x y
    | .inl _, .inr b => b = false
    | .inr b, .inl _ => b = false
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  let G : SimpleGraph (Fin (R - 1) ⊕ Bool) :=
    { Adj := adj
      symm := ⟨by rintro (x | b₁) (y | b₂) h; exacts [h.symm, h, h, h.symm]⟩
      loopless := ⟨by rintro (x | b) h; exacts [G₀.loopless.irrefl x h, h rfl]⟩ }
  have hG_clq : G.cliqueNum ≤ s := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    by_cases htrue : Sum.inr true ∈ K
    · have hsub : K ⊆ ({Sum.inr false, Sum.inr true} : Finset (Fin (R - 1) ⊕ Bool)) := by
        intro w hw
        rcases w with x | b
        · have hadj : G.Adj (Sum.inl x) (Sum.inr true) := hK.isClique hw htrue (by simp)
          exact Bool.noConfusion hadj
        · cases b <;> simp
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simpa))
    · let K₀ : Finset (Fin (R - 1)) := Finset.univ.filter (fun x ↦ Sum.inl x ∈ K)
      have hK₀_clq : G₀.IsClique (K₀ : Set (Fin (R - 1))) := fun x hx y hy hxy ↦
        hK.isClique (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          (fun h ↦ hxy (Sum.inl.inj h))
      have hsub : K ⊆ K₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr false} := by
        intro w hw
        rcases w with x | (_ | _)
        · exact Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact (htrue hw).elim
      have hK₀_le : K₀.card ≤ s - 1 := hK₀_clq.card_le_cliqueNum.trans hω₀
      calc K.card ≤ (K₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr false}).card :=
            Finset.card_le_card hsub
        _ ≤ K₀.card + 1 := (Finset.card_union_le _ _).trans (by simp)
        _ ≤ s := by omega
  have hG_ind : G.indepNum ≤ t := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_cases hfalse : Sum.inr false ∈ I
    · have hsub : I ⊆ ({Sum.inr false} : Finset (Fin (R - 1) ⊕ Bool)) := by
        intro w hw
        rcases w with x | (_ | _)
        · exact (hI.isIndepSet hfalse hw (by simp) (rfl : false = false)).elim
        · exact Finset.mem_singleton_self _
        · exact (hI.isIndepSet hfalse hw (by simp) (by decide : false ≠ true)).elim
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; omega)
    · let I₀ : Finset (Fin (R - 1)) := Finset.univ.filter (fun x ↦ Sum.inl x ∈ I)
      have hI₀_ind : G₀.IsIndepSet (I₀ : Set (Fin (R - 1))) := fun x hx y hy hxy ↦
        hI.isIndepSet (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          (fun h ↦ hxy (Sum.inl.inj h))
      have hsub : I ⊆ I₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr true} := by
        intro w hw
        rcases w with x | (_ | _)
        · exact Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
        · exact (hfalse hw).elim
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hI₀_le : I₀.card ≤ t - 1 := hI₀_ind.card_le_indepNum.trans hα₀
      calc I.card ≤ (I₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr true}).card :=
            Finset.card_le_card hsub
        _ ≤ I₀.card + 1 := (Finset.card_union_le _ _).trans (by simp)
        _ ≤ t := by omega
  have hlt_succ : R + 1 < cliqueRamsey (s + 1) (t + 1) := by
    calc R + 1 = Nat.card (Fin (R - 1) ⊕ Bool) := by simp; omega
      _ < cliqueRamsey (G.cliqueNum + 1) (G.indepNum + 1) :=
        lt_cliqueRamsey_cliqueNum_succ_indepNum_succ G
      _ ≤ cliqueRamsey (s + 1) (t + 1) := cliqueRamsey_mono (by omega) (by omega)
  omega

end ChromaticAndWitnesses

/-! ### 2. Asymptotic Lower Bounds and Exact Limit Superior -/

section LowerBounds

private lemma isBoundedUnder_ge_diag_ramsey_ratio :
    Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) := by
  refine Filter.isBoundedUnder_of ⟨0, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h1 : 1 ≤ cliqueRamsey k k :=
      (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hk hk)
    exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast h1)) (Nat.cast_nonneg k)

/-- **Asymptotic lower bound on `liminf g(n)`**:
`diagRamseyLimInf ^ 2 ≤ liminf_{n → ∞} normalizedMaxRatio n`. -/
theorem diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio :
    diagRamseyLimInf ^ 2 ≤ Filter.liminf normalizedMaxRatio atTop := by
  classical
  set L : ℝ := diagRamseyLimInf with hL_def
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) half_le_diagRamseyLimInf
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (L / 2) (δ / (2 * L))
  have hε_pos : 0 < ε := lt_min (half_pos hL_pos) (div_pos hδ (by positivity))
  have hLε_pos : 0 < L - ε := by
    have : ε ≤ L / 2 := min_le_left _ _
    linarith
  have hsq_sub : L ^ 2 - δ ≤ (L - ε) ^ 2 := by
    have hmul : 2 * L * ε ≤ δ := by
      have hle : ε ≤ δ / (2 * L) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity : 0 < 2 * L), mul_comm] at hle
    nlinarith
  have hev : ∀ᶠ k : ℕ in atTop, L - ε < Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ) := by
    have hlt : L - ε < Filter.liminf
        (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop := by
      rw [← diagRamseyLimInf_def, ← hL_def]; linarith
    exact Filter.eventually_lt_of_lt_liminf hlt isBoundedUnder_ge_diag_ramsey_ratio
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  set K : ℕ := max 2 K₀
  have hK2 : 2 ≤ K := le_max_left 2 K₀
  have hR_K2 : 2 ≤ cliqueRamsey K K :=
    (cliqueRamsey_two_left (by decide : 1 ≤ 2)).symm.trans_le (cliqueRamsey_mono hK2 hK2)
  suffices hlim : (L - ε) ^ 2 ≤ Filter.liminf normalizedMaxRatio atTop by linarith
  refine Filter.le_liminf_of_le isCoboundedUnder_ge_normalizedMaxRatio ?_
  filter_upwards [eventually_ge_atTop (cliqueRamsey K K)] with n hn
  have hex : ∃ m : ℕ, n < cliqueRamsey m m := by
    refine ⟨2 * (n + 1), ?_⟩
    calc n < 2 ^ (n + 1) :=
          Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ ((2 * (n + 1)) / 2) := by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      _ ≤ cliqueRamsey (2 * (n + 1)) (2 * (n + 1)) := two_pow_div_two_le_cliqueRamsey (by omega)
  let m : ℕ := Nat.find hex
  have hm_spec : n < cliqueRamsey m m := Nat.find_spec hex
  have hKm : K + 1 ≤ m := by
    by_contra! hle
    have hmono : cliqueRamsey m m ≤ n :=
      (cliqueRamsey_mono (by omega : m ≤ K) (by omega : m ≤ K)).trans hn
    omega
  set k : ℕ := m - 1
  have hKk : K ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hR_le_n : cliqueRamsey k k ≤ n :=
    not_lt.mp (Nat.find_min hex (by omega : k < m))
  have hn_lt_R : n < cliqueRamsey (k + 1) (k + 1) := by
    simpa [k, Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm_spec
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1_Rkk : 1 ≤ cliqueRamsey k k :=
    (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hk1 hk1)
  have hlog_lb : (L - ε) * (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hk_lt := hK₀ k ((le_max_right 2 K₀).trans hKk)
    have h1 := ((lt_div_iff₀ hk_pos).mp hk_lt).le
    exact h1.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1_Rkk)
      (by exact_mod_cast hR_le_n))
  have hsq_lb : (L - ε) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 / ((k : ℝ) * (k : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hk_pos hk_pos)]
    have h := pow_le_pow_left₀ (by positivity) hlog_lb 2
    linarith [show ((L - ε) * (k : ℝ)) ^ 2 = (L - ε) ^ 2 * ((k : ℝ) * (k : ℝ)) by ring]
  exact hsq_lb.trans (logb_sq_div_le_normalizedMaxRatio_of_lt_cliqueRamsey
    (by omega) hk1 hk1 hn_lt_R)

/-- **Asymptotic lower bound on `limsup g(n)`**:
`offDiagRamseyLimSup ^ 2 ≤ limsup_{n → ∞} normalizedMaxRatio n`. -/
theorem offDiagRamseyLimSup_sq_le_limsup_normalizedMaxRatio :
    offDiagRamseyLimSup ^ 2 ≤ Filter.limsup normalizedMaxRatio atTop := by
  set M : ℝ := offDiagRamseyLimSup with hM_def
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) half_le_offDiagRamseyLimSup
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min (M / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (half_pos hM_pos) (div_pos hδ (by positivity))
  have hMε_pos : 0 < M - ε := by
    have : ε ≤ M / 2 := min_le_left _ _
    linarith
  have hsq_sub : M ^ 2 - δ ≤ (M - ε) ^ 2 := by
    have hmul : 2 * M * ε ≤ δ := by
      have hle : ε ≤ δ / (2 * M) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity : 0 < 2 * M), mul_comm] at hle
    nlinarith
  have hfreq_t : ∃ᶠ t : ℕ in atTop, M - ε < offDiagRamseyMaxRatio t := by
    have hlt : M - ε < Filter.limsup offDiagRamseyMaxRatio atTop := by
      rw [← offDiagRamseyLimSup_def, ← hM_def]; linarith
    exact Filter.frequently_lt_of_lt_limsup isCoboundedUnder_le_offDiagRamseyMaxRatio hlt
  have hfreq_n : ∃ᶠ n : ℕ in atTop, (M - ε) ^ 2 ≤ normalizedMaxRatio n := by
    rw [Filter.frequently_atTop] at hfreq_t ⊢
    intro N₀
    obtain ⟨t, ht_ge, ht_lt⟩ := hfreq_t (max 2 N₀)
    have ht2 : 2 ≤ t := (le_max_left 2 N₀).trans ht_ge
    obtain ⟨s, hs1, hst, hmax⟩ := exists_le_offDiagRamseyMaxRatio (by omega : 1 ≤ t)
    rw [hmax] at ht_lt
    have hs2 : 2 ≤ s := by
      by_contra! hs_lt2
      have hs_eq1 : s = 1 := by omega
      subst hs_eq1
      rw [cliqueRamsey_one_left (by omega : 1 ≤ t), Nat.cast_one, Real.logb_one, zero_div] at ht_lt
      linarith
    set n : ℕ := cliqueRamsey (s + 1) (t + 1) - 1
    have hR_lt_n : cliqueRamsey s t < n := cliqueRamsey_lt_pred_cliqueRamsey_succ_succ hs2 ht2
    have ht_lt_n : t < n :=
      (cliqueRamsey_two_left (by omega : 1 ≤ t)).symm.trans_le (cliqueRamsey_mono hs2 le_rfl)
        |>.trans_lt hR_lt_n
    have hn_ge : N₀ ≤ n := ((le_max_right 2 N₀).trans ht_ge).trans ht_lt_n.le
    have hn_lt_succ : n < cliqueRamsey (s + 1) (t + 1) := by omega
    have hsqrt_pos : 0 < Real.sqrt ((s : ℝ) * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1_Rst : 1 ≤ cliqueRamsey s t :=
      (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hs1 (hs1.trans hst))
    have hlog_lb : (M - ε) * Real.sqrt ((s : ℝ) * (t : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
      ((lt_div_iff₀ hsqrt_pos).mp ht_lt).le.trans
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1_Rst)
          (by exact_mod_cast hR_lt_n.le))
    have hsq_lb : (M - ε) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 / ((s : ℝ) * (t : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < (s : ℝ) * (t : ℝ))]
      have h := pow_le_pow_left₀ (by positivity) hlog_lb 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
    exact ⟨n, hn_ge, hsq_lb.trans (logb_sq_div_le_normalizedMaxRatio_of_lt_cliqueRamsey
      (by omega) hs1 (by omega) hn_lt_succ)⟩
  have hlim : (M - ε) ^ 2 ≤ Filter.limsup normalizedMaxRatio atTop :=
    Filter.le_limsup_of_frequently_le hfreq_n isBoundedUnder_le_normalizedMaxRatio
  linarith

/-- Combined asymptotic lower bounds `L ^ 2 ≤ liminf_{n → ∞} g(n)` and
`M ^ 2 ≤ limsup_{n → ∞} g(n)`. -/
theorem liminf_and_limsup_normalizedMaxRatio_ge :
    diagRamseyLimInf ^ 2 ≤ Filter.liminf normalizedMaxRatio atTop ∧
      offDiagRamseyLimSup ^ 2 ≤ Filter.limsup normalizedMaxRatio atTop :=
  ⟨diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio,
    offDiagRamseyLimSup_sq_le_limsup_normalizedMaxRatio⟩

/-- **Exact evaluation of `limsup_{n → ∞} g(n)`**:
`limsup_{n → ∞} normalizedMaxRatio n = offDiagRamseyLimSup ^ 2`. -/
theorem limsup_normalizedMaxRatio_eq :
    Filter.limsup normalizedMaxRatio atTop = offDiagRamseyLimSup ^ 2 :=
  le_antisymm limsup_normalizedMaxRatio_le offDiagRamseyLimSup_sq_le_limsup_normalizedMaxRatio

end LowerBounds

/-! ### 3. Conditional Diagonal-to-Ratio Limit Theorem -/

section ConditionalLimit

/-- **Conditional limit for `normalizedMaxRatio`**: if
`SimpleGraph.WeakMultRamseyDiagonalConjecture` holds and `log₂ R(k, k) / k → ℓ` as `k → ∞`, then
`normalizedMaxRatio n → ℓ ^ 2` as `n → ∞`. -/
theorem tendsto_normalizedMaxRatio_of_tendsto
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) {ℓ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop (nhds ℓ)) :
    Tendsto normalizedMaxRatio atTop (nhds (ℓ ^ 2)) := by
  have hL : diagRamseyLimInf = ℓ := by rw [diagRamseyLimInf_def]; exact hlim.liminf_eq
  have hD : diagRamseyLimSup = ℓ := by rw [diagRamseyLimSup_def]; exact hlim.limsup_eq
  have hM : offDiagRamseyLimSup = ℓ :=
    (diagRamseyLimSup_eq_offDiagRamseyLimSup hconj).symm.trans hD
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    isBoundedUnder_le_normalizedMaxRatio isBoundedUnder_ge_normalizedMaxRatio
  · exact hL ▸ diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio
  · exact hM ▸ limsup_normalizedMaxRatio_le

/-- **Conditional quotient limit for `maxChiOmegaRatio`**: if
`SimpleGraph.WeakMultRamseyDiagonalConjecture` holds and `log₂ R(k, k) / k → ℓ` as `k → ∞`, then
`maxChiOmegaRatio n / (n / (log₂ n)^2) → ℓ ^ 2` as `n → ∞`. -/
theorem tendsto_maxChiOmegaRatio_div_of_tendsto
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) {ℓ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop (nhds ℓ)) :
    Tendsto (fun n : ℕ ↦ maxChiOmegaRatio n / ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2))
      atTop (nhds (ℓ ^ 2)) := by
  refine (tendsto_normalizedMaxRatio_of_tendsto hconj hlim).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  rw [normalizedMaxRatio_def, div_div_eq_mul_div]
  ring

/-- **Conditional little-`o` asymptotic expansion for `maxChiOmegaRatio`**: if
`SimpleGraph.WeakMultRamseyDiagonalConjecture` holds and `log₂ R(k, k) / k → ℓ` as `k → ∞`, then
`f(n) - ℓ ^ 2 * (n / (log₂ n)^2) = o(n / (log₂ n)^2)` as `n → ∞`. -/
theorem maxChiOmegaRatio_sub_isLittleO_of_tendsto
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) {ℓ : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 2 (cliqueRamsey k k : ℝ) / (k : ℝ)) atTop (nhds ℓ)) :
    (fun n : ℕ ↦ maxChiOmegaRatio n - ℓ ^ 2 * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    positivity
  rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [hg_pos] with n hn h0; linarith)]
  have hsub := (tendsto_maxChiOmegaRatio_div_of_tendsto hconj hlim).sub_const (ℓ ^ 2)
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [hg_pos] with n hn
  rw [sub_div, mul_div_cancel_right₀ _ hn.ne']

end ConditionalLimit

/-! ### 4. Appendix A: Ramsey Diagonal Conjectures and Arithmetic Counterexample -/

section AppendixDiagonalConjecture

/-- **Ordered sum-to-product majorization**: whenever `s₁ ≤ s₂ ≤ t₂ ≤ t₁` and
`s₁ + t₁ ≤ s₂ + t₂` in `ℕ`, one has `s₁ * t₁ ≤ s₂ * t₂`. -/
theorem mul_le_of_ordered_add_le {s₁ s₂ t₂ t₁ : ℕ}
    (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₂) (ht : t₂ ≤ t₁) (hadd : s₁ + t₁ ≤ s₂ + t₂) :
    s₁ * t₁ ≤ s₂ * t₂ := by
  calc s₁ * t₁ = s₁ * t₂ + s₁ * (t₁ - t₂) := by rw [← Nat.mul_add, Nat.add_sub_of_le ht]
    _ ≤ s₁ * t₂ + t₂ * (s₂ - s₁) :=
      Nat.add_le_add_left (Nat.mul_le_mul (hs.trans hst) (by omega)) _
    _ = s₂ * t₂ := by rw [Nat.mul_comm t₂, ← Nat.add_mul, Nat.add_comm s₁, Nat.sub_add_cancel hs]

/-- **Implication from Multiplicative RDC to Additive RDC**:
`SimpleGraph.MultRamseyDiagonalConjecture` implies `SimpleGraph.RamseyDiagonalConjecture` via the
ordered majorization `s₁ + t₁ ≤ s₂ + t₂ → s₁ * t₁ ≤ s₂ * t₂`. -/
theorem multRamseyDiagonalConjecture_imp_ramseyDiagonalConjecture
    (h : SimpleGraph.MultRamseyDiagonalConjecture) :
    SimpleGraph.RamseyDiagonalConjecture :=
  fun _ _ _ _ hs hst ht hadd ↦ h hs hst ht (mul_le_of_ordered_add_le hs hst ht hadd)

/-- **Implication from Multiplicative RDC to Weak Multiplicative RDC**:
`SimpleGraph.MultRamseyDiagonalConjecture` implies `SimpleGraph.WeakMultRamseyDiagonalConjecture`.
-/
theorem multRamseyDiagonalConjecture_imp_weakMultRamseyDiagonalConjecture
    (h : SimpleGraph.MultRamseyDiagonalConjecture) :
    SimpleGraph.WeakMultRamseyDiagonalConjecture :=
  h.weakMultRamseyDiagonalConjecture

/-- **Strict positive counterexample to the converse product-to-sum implication**: the strictly
increasing quadruple `(s₁, s₂, t₂, t₁) = (3, 5, 6, 9)` satisfies `3 ≤ s₁ < s₂ < t₂ < t₁` and
`s₁ * t₁ = 27 ≤ 30 = s₂ * t₂`, whereas `s₂ + t₂ = 11 < 12 = s₁ + t₁`. -/
theorem exists_strict_pos_mul_le_and_add_gt :
    ∃ s₁ s₂ t₂ t₁ : ℕ,
      3 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ < t₂ ∧ t₂ < t₁ ∧ s₁ * t₁ ≤ s₂ * t₂ ∧ s₂ + t₂ < s₁ + t₁ :=
  ⟨3, 5, 6, 9, by decide⟩

/-- **Refutation of the product-to-sum implication over positive ordered quadruples**: `1 ≤ s₁`,
`s₁ ≤ s₂ ≤ t₂ ≤ t₁`, and `s₁ * t₁ ≤ s₂ * t₂` do not in general imply `s₁ + t₁ ≤ s₂ + t₂`. -/
theorem not_forall_pos_add_le_of_mul_le :
    ¬ ∀ ⦃s₁ s₂ t₂ t₁ : ℕ⦄,
      1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t₂ → t₂ ≤ t₁ → s₁ * t₁ ≤ s₂ * t₂ → s₁ + t₁ ≤ s₂ + t₂ := by
  intro h
  obtain ⟨s₁, s₂, t₂, t₁, _, hs, hst, ht, hmul, hlt⟩ := exists_strict_pos_mul_le_and_add_gt
  exact Nat.not_le_of_gt hlt (h (by omega) hs.le hst.le ht.le hmul)

end AppendixDiagonalConjecture

end Papers.arxiv_2512_16062
