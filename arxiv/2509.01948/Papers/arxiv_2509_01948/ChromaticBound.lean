module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Borel Kernels in Borel
   Directed Graphs", arXiv:2509.01948, https://arxiv.org/abs/2509.01948. Original paper
   copyright (c) 2025-2026 Ruijun Wang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2509_01948.PaleyTournament

import Papers.arxiv_2509_01948.QuasiKernel

/-!
# Dominating Borel Subgraphs, Palamourdas' Dichotomy, and Borel Kernel Obstructions

Dominating Borel subgraph chromatic bounds, Palamourdas' Borel chromatic dichotomy for
bounded-out-degree Borel directed graphs, Borel kernel chromatic obstructions, and free-group
Bernoulli Schreier specializations (under standard Lean axioms):
1. **Arithmetic and Borel coloring patching**: divisibility of $(n + 1)(n + 2)$ by $2$, the exact
   triangular recurrence, $1$-coloring of independent subsets, and measurable union/complement
   patching (`Papers.arxiv_2509_01948.borelChromaticNumber_le_add_of_measurableSet`).
2. **Dominating Borel subgraphs and Palamourdas' dichotomy**: Borel sets $M \subseteq X$ with
   $\chi_B(\tilde{D}[M]) \le n + 1$ and $\rho(x, M) \le 1$ everywhere, yielding
   $\aleph_0 \le \chi_B(\tilde{D})$ or $\chi_B(\tilde{D}) \le (n + 1)(n + 2) / 2$ for
   bounded-out-degree $n$ Borel digraphs and functional digraphs.
3. **Borel kernel obstructions and $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$**: the
   $(n + 1)(n + 2) / 2 + 1$ kernel chromatic bound, nonexistence of Borel kernels at out-degree $2$
   and chromatic number $5$, and uncountable non-abelian free-group Bernoulli Schreier witnesses.

## Main declarations

- `Papers.arxiv_2509_01948.two_dvd_succ_mul_add_two`,
  `Papers.arxiv_2509_01948.succ_mul_add_two_div_two_add`,
  `Papers.arxiv_2509_01948.IsIndependent.borelChromaticNumber_induce_le_one`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_induce_union_le_add`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_le_add_of_measurableSet`.
- `Papers.arxiv_2509_01948.exists_borel_dominating_of_hasBoundedOutDegree`,
  `Papers.arxiv_2509_01948.exists_borel_dominating_borelChromaticNumber_le`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_infinite_or_le_of_hasBoundedOutDegree`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_infinite_or_le`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_lt_aleph0`,
  `Papers.arxiv_2509_01948.isBorel_ofFunctions_of_standardBorel`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_ofFunctions_infinite_or_le`.
- `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_isBorelKernel_of_hasBoundedOutDegree`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_isBorelKernel`,
  `Papers.arxiv_2509_01948.not_exists_isBorelKernel_of_hasBoundedOutDegree_two`,
  `Papers.arxiv_2509_01948.not_exists_isBorelKernel_of_outDegree_two`,
  `Papers.arxiv_2509_01948.not_exists_isBorelKernel_regularTournament5`.
- `Papers.arxiv_2509_01948.exists_isBorelQuasiKernel_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.exists_borel_dominating_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.borelChromaticNumber_bernoulliFreeSchreier_freeGroupFin_le`,
  `Papers.arxiv_2509_01948.nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin_two`.

## Source correspondence

- `main.tex` (Ruijun Wang, *Borel Kernels in Borel Directed Graphs*,
  `arXiv:2509.01948`):
  - Section 1 (`\label{thm:1.1}`, lines 78–86) and Section 4 (`\label{sec:4}`, lines 189–197):
    `Papers.arxiv_2509_01948.two_dvd_succ_mul_add_two`,
    `Papers.arxiv_2509_01948.succ_mul_add_two_div_two_add`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_le_add_of_measurableSet`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_infinite_or_le_of_hasBoundedOutDegree`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_infinite_or_le`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_lt_aleph0`,
    `Papers.arxiv_2509_01948.isBorel_ofFunctions_of_standardBorel`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_ofFunctions_infinite_or_le`.
  - Section 4 (`\label{Dominate}`, lines 178–185):
    `Papers.arxiv_2509_01948.IsIndependent.borelChromaticNumber_induce_le_one`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_induce_union_le_add`,
    `Papers.arxiv_2509_01948.exists_borel_dominating_of_hasBoundedOutDegree`,
    `Papers.arxiv_2509_01948.exists_borel_dominating_borelChromaticNumber_le`.
  - Section 5 (`\label{sec:5}`, line 212):
    `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_isBorelKernel_of_hasBoundedOutDegree`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_le_of_isBorelKernel`,
    `Papers.arxiv_2509_01948.not_exists_isBorelKernel_of_hasBoundedOutDegree_two`,
    `Papers.arxiv_2509_01948.not_exists_isBorelKernel_of_outDegree_two`,
    `Papers.arxiv_2509_01948.not_exists_isBorelKernel_regularTournament5`,
    `Papers.arxiv_2509_01948.exists_isBorelQuasiKernel_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `Papers.arxiv_2509_01948.exists_borel_dominating_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `Papers.arxiv_2509_01948.borelChromaticNumber_bernoulliFreeSchreier_freeGroupFin_le`,
    `Papers.arxiv_2509_01948.nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `Papers.arxiv_2509_01948.nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin_two`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2509_01948

open Descriptive

public section

open Cardinal Set

section ArithmeticAndPatching

/-- For every natural number $n$, the product $(n + 1)(n + 2)$ is divisible by $2$. -/
theorem two_dvd_succ_mul_add_two (n : ℕ) : 2 ∣ (n + 1) * (n + 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · let m := n / 2 + 1
    refine ⟨(n + 1) * m, ?_⟩
    rw [show n + 2 = 2 * m by omega, ← mul_assoc, mul_comm (n + 1) 2, mul_assoc]
  · let m := (n + 1) / 2
    exact ⟨m * (n + 2), by rw [show n + 1 = 2 * m by omega, mul_assoc]⟩

/-- Exact integer-division recurrence $(n + 1)(n + 2) / 2 + (n + 2) = (n + 2)(n + 3) / 2$. -/
theorem succ_mul_add_two_div_two_add (n : ℕ) :
    (n + 1) * (n + 2) / 2 + (n + 2) = (n + 2) * (n + 3) / 2 := by
  obtain ⟨k, hk⟩ := two_dvd_succ_mul_add_two n
  have hnext : (n + 2) * (n + 3) = 2 * (k + (n + 2)) := by
    calc
      (n + 2) * (n + 3) = (n + 2) * (n + 1) + (n + 2) * 2 := by rw [← mul_add]
      _ = (n + 1) * (n + 2) + 2 * (n + 2) := by rw [mul_comm (n + 2) (n + 1), mul_comm (n + 2) 2]
      _ = 2 * k + 2 * (n + 2) := by rw [hk]
      _ = 2 * (k + (n + 2)) := by rw [← mul_add]
  rw [hk, hnext]; omega

/-- Every independent vertex set $A$ in $D$ induces a subgraph of $\tilde{D}$ with Borel chromatic
number at most $1$. -/
theorem IsIndependent.borelChromaticNumber_induce_le_one {X : Type*} [MeasurableSpace X]
    {D : RelDigraph X} {A : Set X} (hA : IsIndependent D A) :
    ((symmetrize D).induce A).borelChromaticNumber ≤ (1 : ℕ) :=
  (((symmetrize D).induce A).borelChromaticNumber_le_natCast_iff 1).mpr
    ⟨fun _ ↦ 0, measurable_const, fun x y hadj _ ↦
      (adj_symmetrize_iff.mp hadj).elim (isIndependent_iff.mp hA x.2 y.2)
        (isIndependent_iff.mp hA y.2 x.2)⟩

private lemma borelChromaticNumber_empty_symmetrize_le_one {X : Type*} [MeasurableSpace X]
    {D : RelDigraph X} (hOut : HasBoundedOutDegree D 0) :
    (symmetrize D).borelChromaticNumber ≤ (1 : ℕ) := by
  have hEmpty : D = RelDigraph.empty X := hasBoundedOutDegree_zero_iff.mp hOut
  refine ((symmetrize D).borelChromaticNumber_le_natCast_iff 1).mpr
    ⟨fun _ ↦ 0, measurable_const, fun x y hadj _ ↦ ?_⟩
  rw [hEmpty] at hadj
  exact (adj_symmetrize_iff.mp hadj).elim (RelDigraph.not_adj_empty x y)
    (RelDigraph.not_adj_empty y x)

private lemma borelChromaticNumber_induce_image_subtype_le {X : Type*} [MeasurableSpace X]
    (G : RelDigraph X) {A : Set X} (S : Set A) :
    (G.induce (Subtype.val '' S)).borelChromaticNumber ≤
      ((G.induce A).induce S).borelChromaticNumber := by
  have hmem : ∀ z : ↑(Subtype.val '' S), (⟨z.1, Subtype.coe_image_subset A S z.2⟩ : A) ∈ S := by
    intro z; obtain ⟨u, hu, hval⟩ := z.2
    exact (show (⟨z.1, Subtype.coe_image_subset A S z.2⟩ : A) = u from Subtype.ext hval.symm) ▸ hu
  have hmeasA : Measurable (fun z : ↑(Subtype.val '' S) ↦
      (⟨z.1, Subtype.coe_image_subset A S z.2⟩ : A)) :=
    (measurable_subtype_coe : Measurable (Subtype.val : ↑(Subtype.val '' S) → X)).subtype_mk
  exact RelDigraph.borelChromaticNumber_le_of_hasBorelHom
    ⟨fun z ↦ ⟨⟨z.1, Subtype.coe_image_subset A S z.2⟩, hmem z⟩, hmeasA.subtype_mk,
      fun _ _ hadj ↦ hadj⟩

/-- Patching Borel colorings across a measurable union: if $A, B \subseteq X$ are measurable sets
whose induced subgraphs in $\tilde{D}$ have Borel chromatic numbers bounded by $k_1$ and $k_2$,
then $\tilde{D}[A \cup B]$ has Borel chromatic number bounded by $k_1 + k_2$. -/
theorem borelChromaticNumber_induce_union_le_add {X : Type*} [MeasurableSpace X]
    (D : RelDigraph X) {A B : Set X} {k₁ k₂ : ℕ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h₁ : ((symmetrize D).induce A).borelChromaticNumber ≤ (k₁ : ℕ))
    (h₂ : ((symmetrize D).induce B).borelChromaticNumber ≤ (k₂ : ℕ)) :
    ((symmetrize D).induce (A ∪ B)).borelChromaticNumber ≤ (k₁ + k₂ : ℕ) := by
  classical
  obtain ⟨c₁, hc₁⟩ := (((symmetrize D).induce A).borelChromaticNumber_le_natCast_iff k₁).mp h₁
  obtain ⟨c₂, hc₂⟩ := (((symmetrize D).induce B).borelChromaticNumber_le_natCast_iff k₂).mp h₂
  let c : ↑(A ∪ B) → Fin (k₁ + k₂) := fun x ↦
    if hx : x.1 ∈ A then Fin.castAdd k₂ (c₁ ⟨x.1, hx⟩)
    else Fin.natAdd k₁ (c₂ ⟨x.1, x.2.resolve_left hx⟩)
  refine (((symmetrize D).induce (A ∪ B)).borelChromaticNumber_le_natCast_iff (k₁ + k₂)).mpr
    ⟨c, measurable_to_countable' fun i ↦ ?_, fun x y hadj hEq ↦ ?_⟩
  · by_cases hi : i.val < k₁
    · let i₁ : Fin k₁ := ⟨i.val, hi⟩
      let U₁ : Set X := Subtype.val '' (c₁ ⁻¹' {i₁})
      have hU₁ : MeasurableSet U₁ :=
        (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr
          (hc₁.measurable (MeasurableSet.singleton i₁))
      have hpre : c ⁻¹' {i} = Subtype.val ⁻¹' U₁ := by
        ext x; simp only [c, mem_preimage, mem_singleton_iff, U₁, mem_image, Subtype.exists]
        split_ifs with hx
        · simp only [Fin.ext_iff, Fin.val_castAdd]
          exact ⟨fun hval ↦ ⟨x.1, hx, hval, rfl⟩,
            fun ⟨_, _, hval, hxEq⟩ ↦ by subst hxEq; exact hval⟩
        · simp only [Fin.ext_iff, Fin.val_natAdd]
          exact ⟨fun hval ↦ absurd hval (by omega),
            fun ⟨_, hxA, _, hxEq⟩ ↦ False.elim (hx (hxEq ▸ hxA))⟩
      rw [hpre]; exact hU₁.preimage measurable_subtype_coe
    · let i₂ : Fin k₂ := ⟨i.val - k₁, by omega⟩
      let U₂ : Set X := Subtype.val '' (c₂ ⁻¹' {i₂})
      have hU₂ : MeasurableSet U₂ :=
        (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr
          (hc₂.measurable (MeasurableSet.singleton i₂))
      have hpre : c ⁻¹' {i} = (Subtype.val ⁻¹' A)ᶜ ∩ (Subtype.val ⁻¹' U₂) := by
        ext x; simp only [c, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, U₂,
          mem_image, Subtype.exists]
        split_ifs with hx
        · simp only [Fin.ext_iff, Fin.val_castAdd, hx, not_true_eq_false, false_and, iff_false]
          have hlt : (c₁ ⟨x.1, hx⟩).val < k₁ := (c₁ ⟨x.1, hx⟩).isLt; omega
        · simp only [Fin.ext_iff, Fin.val_natAdd, hx, not_false_eq_true, true_and]
          refine ⟨fun hval ↦ ⟨x.1, x.2.resolve_left hx, by dsimp [i₂]; omega, rfl⟩, ?_⟩
          rintro ⟨_, _, hval, hxEq⟩; subst hxEq; dsimp [i₂] at hval; omega
      rw [hpre]
      exact (hA.preimage measurable_subtype_coe).compl.inter (hU₂.preimage measurable_subtype_coe)
  · dsimp only [c] at hEq
    split_ifs at hEq with hx hy hy
    · exact hc₁.isColoring
        (show ((symmetrize D).induce A).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hadj)
        (Fin.castAdd_injective k₁ k₂ hEq)
    · have hval := congrArg Fin.val hEq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have hlt : (c₁ ⟨x.1, hx⟩).val < k₁ := (c₁ ⟨x.1, hx⟩).isLt; omega
    · have hval := congrArg Fin.val hEq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have hlt : (c₁ ⟨y.1, hy⟩).val < k₁ := (c₁ ⟨y.1, hy⟩).isLt; omega
    · exact hc₂.isColoring (show ((symmetrize D).induce B).Adj ⟨x.1, x.2.resolve_left hx⟩
        ⟨y.1, y.2.resolve_left hy⟩ from hadj) (Fin.natAdd_injective k₂ k₁ hEq)

/-- Patching Borel colorings across a measurable vertex set $M$ and its complement $M^c$: if
$\chi_B(\tilde{D}[M^c]) \le k_1$ and $\chi_B(\tilde{D}[M]) \le k_2$, then
$\chi_B(\tilde{D}) \le k_1 + k_2$. -/
theorem borelChromaticNumber_le_add_of_measurableSet {X : Type*} [MeasurableSpace X]
    (D : RelDigraph X) {M : Set X} {k₁ k₂ : ℕ} (hM : MeasurableSet M)
    (h₁ : ((symmetrize D).induce Mᶜ).borelChromaticNumber ≤ (k₁ : ℕ))
    (h₂ : ((symmetrize D).induce M).borelChromaticNumber ≤ (k₂ : ℕ)) :
    (symmetrize D).borelChromaticNumber ≤ (k₁ + k₂ : ℕ) := by
  have hHom : (symmetrize D).HasBorelHom ((symmetrize D).induce (Mᶜ ∪ M)) :=
    ⟨fun x ↦ ⟨x, (compl_union_self M).symm ▸ mem_univ x⟩, measurable_id.subtype_mk,
      fun _ _ hadj ↦ hadj⟩
  exact (RelDigraph.borelChromaticNumber_le_of_hasBorelHom hHom).trans
    (borelChromaticNumber_induce_union_le_add D hM.compl hM h₁ h₂)

private lemma hasBoundedOutDegree_induce_compl_union_inNeighborhood {X : Type*}
    {D : RelDigraph X} {n : ℕ} (hOut : HasBoundedOutDegree D (n + 1))
    {M' : Set X} (hQK : IsQuasiKernel D M') :
    HasBoundedOutDegree (D.induce (M' ∪ inNeighborhood D M')ᶜ) n := by
  refine hOut.induce_pred fun x hxA ↦ ?_
  rcases setEdist_le_two_iff.mp (hQK.isBoundedGapRecurrent x) with hxM' | hxIn | ⟨y, hxy, hyIn⟩
  · exact False.elim (hxA (Or.inl hxM'))
  · exact False.elim (hxA (Or.inr hxIn))
  · exact ⟨y, fun hyA ↦ hyA (Or.inr hyIn), hxy⟩

private lemma hasBoundedOutDegree_induce_compl_of_setEdist_le_one {X : Type*}
    {D : RelDigraph X} {n : ℕ} (hOut : HasBoundedOutDegree D (n + 1))
    {M : Set X} (hdom : ∀ x : X, setEdist D x M ≤ 1) :
    HasBoundedOutDegree (D.induce Mᶜ) n := by
  refine hOut.induce_pred fun x hxMc ↦ ?_
  rcases setEdist_le_one_iff.mp (hdom x) with hxM | ⟨y, hyM, hxy⟩
  · exact False.elim (hxMc hxM)
  · exact ⟨y, fun hyMc ↦ hyMc hyM, hxy⟩

private lemma dominating_zero_univ {X : Type*} [MeasurableSpace X]
    {D : RelDigraph X} (hOut : HasBoundedOutDegree D 0) :
    MeasurableSet (univ : Set X) ∧
      ((symmetrize D).induce (univ : Set X)).borelChromaticNumber ≤ (0 + 1 : ℕ) ∧
      ∀ x : X, setEdist D x univ ≤ 1 := by
  have hEmpty : D = RelDigraph.empty X := hasBoundedOutDegree_zero_iff.mp hOut
  have hInd : IsIndependent D univ := by
    rw [isIndependent_iff, hEmpty]
    exact fun x _ y _ hadj ↦ RelDigraph.not_adj_empty x y hadj
  exact ⟨MeasurableSet.univ, hInd.borelChromaticNumber_induce_le_one,
    fun x ↦ setEdist_le_one_iff.mpr (Or.inl (mem_univ x))⟩

private lemma dominating_union_of_induce_compl {X : Type*} [MeasurableSpace X]
    {D : RelDigraph X} {n : ℕ} {M' : Set X} (hM' : IsBorelQuasiKernel D M')
    (hA : MeasurableSet (M' ∪ inNeighborhood D M')ᶜ)
    {M₀ : Set ↑(M' ∪ inNeighborhood D M')ᶜ} (hM₀_meas : MeasurableSet M₀)
    (hM₀_chi :
      ((symmetrize (D.induce (M' ∪ inNeighborhood D M')ᶜ)).induce M₀).borelChromaticNumber ≤
        (n + 1 : ℕ))
    (hM₀_dom : ∀ x : ↑(M' ∪ inNeighborhood D M')ᶜ,
      setEdist (D.induce (M' ∪ inNeighborhood D M')ᶜ) x M₀ ≤ 1) :
    MeasurableSet (M' ∪ Subtype.val '' M₀) ∧
      ((symmetrize D).induce (M' ∪ Subtype.val '' M₀)).borelChromaticNumber ≤ (n + 1 + 1 : ℕ) ∧
      ∀ x : X, setEdist D x (M' ∪ Subtype.val '' M₀) ≤ 1 := by
  let A : Set X := (M' ∪ inNeighborhood D M')ᶜ
  let M₀_img : Set X := Subtype.val '' M₀
  have hM₀_img_meas : MeasurableSet M₀_img :=
    (MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr hM₀_meas
  have hM₀_img_chi : ((symmetrize D).induce M₀_img).borelChromaticNumber ≤ (n + 1 : ℕ) := by
    refine (borelChromaticNumber_induce_image_subtype_le (symmetrize D) M₀).trans ?_
    simpa only [symmetrize_induce] using hM₀_chi
  have hUnion_chi :
      ((symmetrize D).induce (M' ∪ M₀_img)).borelChromaticNumber ≤ (n + 1 + 1 : ℕ) := by
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact borelChromaticNumber_induce_union_le_add D hM'.measurableSet hM₀_img_meas
      hM'.isQuasiKernel.isIndependent.borelChromaticNumber_induce_le_one hM₀_img_chi
  refine ⟨hM'.measurableSet.union hM₀_img_meas, hUnion_chi, fun x ↦ ?_⟩
  by_cases hxA : x ∈ A
  · let x₀ : A := ⟨x, hxA⟩
    calc
      setEdist D x (M' ∪ M₀_img) ≤ setEdist D x M₀_img := setEdist_anti subset_union_right
      _ ≤ setEdist (D.induce A) x₀ M₀ := setEdist_subtype_val_image_le D A M₀ x₀
      _ ≤ 1 := hM₀_dom x₀
  · have hxMem : x ∈ M' ∨ x ∈ inNeighborhood D M' := by
      simpa only [A, mem_compl_iff, mem_union, Classical.not_not] using hxA
    exact (setEdist_anti subset_union_left).trans (setEdist_le_one_iff.mpr hxMem)

/-- Every Borel directed graph $D$ on a standard Borel space with finite Borel chromatic number
$\chi_B(\tilde{D}) < \aleph_0$ and bounded out-degree $n$ admits a Borel set $M \subseteq X$ such
that $\chi_B(\tilde{D}[M]) \le n + 1$ and $\rho(x, M) \le 1$ for all $x \in X$. -/
theorem exists_borel_dominating_of_hasBoundedOutDegree {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hFin : (symmetrize D).borelChromaticNumber < ℵ₀)
    (hOut : HasBoundedOutDegree D n) :
    ∃ M : Set X, MeasurableSet M ∧ ((symmetrize D).induce M).borelChromaticNumber ≤ (n + 1 : ℕ) ∧
      ∀ x : X, setEdist D x M ≤ 1 := by
  induction n generalizing X with
  | zero => exact ⟨univ, dominating_zero_univ hOut⟩
  | succ n ih =>
    obtain ⟨M', hM'⟩ :=
      exists_isBorelQuasiKernel_of_countable_outSet hBorel hOut.countable_outSet hFin
    let A : Set X := (M' ∪ inNeighborhood D M')ᶜ
    have hA : MeasurableSet A := (hM'.measurableSet.union
      (measurableSet_inNeighborhood_of_countable_outSet hBorel hOut.countable_outSet
        hM'.measurableSet)).compl
    have : StandardBorelSpace A := hA.standardBorel
    have hFinA : (symmetrize (D.induce A)).borelChromaticNumber < ℵ₀ := by
      rw [symmetrize_induce]
      exact ((symmetrize D).borelChromaticNumber_induce_le A).trans_lt hFin
    obtain ⟨M₀, hM₀_meas, hM₀_chi, hM₀_dom⟩ := ih (hBorel.induce A) hFinA
      (hasBoundedOutDegree_induce_compl_union_inNeighborhood hOut hM'.isQuasiKernel)
    exact ⟨M' ∪ Subtype.val '' M₀, dominating_union_of_induce_compl hM' hA hM₀_meas hM₀_chi hM₀_dom⟩

/-- Every locally countable Borel directed graph $D$ on a standard Borel space with finite Borel
chromatic number $\chi_B(\tilde{D}) < \aleph_0$ and bounded out-degree $n$ admits a Borel set
$M \subseteq X$ with $\chi_B(\tilde{D}[M]) \le n + 1$ and $\rho(x, M) \le 1$ for all $x \in X$. -/
theorem exists_borel_dominating_borelChromaticNumber_le {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hLoc : IsLocallyCountable D)
    (hFin : (symmetrize D).borelChromaticNumber < ℵ₀) (hOut : HasBoundedOutDegree D n) :
    ∃ M : Set X, MeasurableSet M ∧ ((symmetrize D).induce M).borelChromaticNumber ≤ (n + 1 : ℕ) ∧
      ∀ x : X, setEdist D x M ≤ 1 := by
  induction n generalizing X with
  | zero => exact ⟨univ, dominating_zero_univ hOut⟩
  | succ n ih =>
    obtain ⟨M', hM'⟩ := exists_isBorelQuasiKernel hBorel hLoc hFin
    let A : Set X := (M' ∪ inNeighborhood D M')ᶜ
    have hA : MeasurableSet A :=
      (hM'.measurableSet.union (measurableSet_inNeighborhood hBorel hLoc hM'.measurableSet)).compl
    have : StandardBorelSpace A := hA.standardBorel
    have hFinA : (symmetrize (D.induce A)).borelChromaticNumber < ℵ₀ := by
      rw [symmetrize_induce]
      exact ((symmetrize D).borelChromaticNumber_induce_le A).trans_lt hFin
    obtain ⟨M₀, hM₀_meas, hM₀_chi, hM₀_dom⟩ := ih (hBorel.induce A) (hLoc.induce A) hFinA
      (hasBoundedOutDegree_induce_compl_union_inNeighborhood hOut hM'.isQuasiKernel)
    exact ⟨M' ∪ Subtype.val '' M₀, dominating_union_of_induce_compl hM' hA hM₀_meas hM₀_chi hM₀_dom⟩

private lemma borelChromaticNumber_step_of_dominating {X : Type*} [MeasurableSpace X]
    {D : RelDigraph X} {n : ℕ} {M : Set X} (hFin : (symmetrize D).borelChromaticNumber < ℵ₀)
    (hM_meas : MeasurableSet M)
    (hM_chi : ((symmetrize D).induce M).borelChromaticNumber ≤ (n + 1 + 1 : ℕ))
    (hMc_dich : ℵ₀ ≤ (symmetrize (D.induce Mᶜ)).borelChromaticNumber ∨
      (symmetrize (D.induce Mᶜ)).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ)) :
    (symmetrize D).borelChromaticNumber ≤ ((n + 1 + 1) * (n + 1 + 2) / 2 : ℕ) := by
  have hFinMc : (symmetrize (D.induce Mᶜ)).borelChromaticNumber < ℵ₀ := by
    rw [symmetrize_induce]
    exact ((symmetrize D).borelChromaticNumber_induce_le Mᶜ).trans_lt hFin
  have hMc_chi : ((symmetrize D).induce Mᶜ).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) := by
    rw [← symmetrize_induce]; exact hMc_dich.resolve_left (not_le_of_gt hFinMc)
  rw [← succ_mul_add_two_div_two_add n]
  exact borelChromaticNumber_le_add_of_measurableSet D hM_meas hMc_chi hM_chi

/-- **Palamourdas' Borel chromatic dichotomy (general bounded-out-degree form)**: for any Borel
directed graph $D$ on a standard Borel space with bounded out-degree $n$, the Borel chromatic
number $\chi_B(\tilde{D})$ is either at least $\aleph_0$ or at most $(n + 1)(n + 2) / 2$. -/
theorem borelChromaticNumber_infinite_or_le_of_hasBoundedOutDegree {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hOut : HasBoundedOutDegree D n) :
    ℵ₀ ≤ (symmetrize D).borelChromaticNumber ∨
      (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) := by
  induction n generalizing X with
  | zero => exact Or.inr (borelChromaticNumber_empty_symmetrize_le_one hOut)
  | succ n ih =>
    rcases le_or_gt ℵ₀ (symmetrize D).borelChromaticNumber with hInf | hFin
    · exact Or.inl hInf
    · obtain ⟨M, hM_meas, hM_chi, hM_dom⟩ :=
        exists_borel_dominating_of_hasBoundedOutDegree hBorel hFin hOut
      have : StandardBorelSpace (↑Mᶜ) := hM_meas.compl.standardBorel
      exact Or.inr (borelChromaticNumber_step_of_dominating hFin hM_meas hM_chi
        (ih (hBorel.induce Mᶜ) (hasBoundedOutDegree_induce_compl_of_setEdist_le_one hOut hM_dom)))

/-- **Palamourdas' Borel chromatic dichotomy**: for any locally countable Borel directed graph $D$
on a standard Borel space with bounded out-degree $n$, the Borel chromatic number
$\chi_B(\tilde{D})$ is either infinite ($\ge \aleph_0$) or bounded above by $(n + 1)(n + 2) / 2$. -/
theorem borelChromaticNumber_infinite_or_le {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hLoc : IsLocallyCountable D) (hOut : HasBoundedOutDegree D n) :
    ℵ₀ ≤ (symmetrize D).borelChromaticNumber ∨
      (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) := by
  induction n generalizing X with
  | zero => exact Or.inr (borelChromaticNumber_empty_symmetrize_le_one hOut)
  | succ n ih =>
    rcases le_or_gt ℵ₀ (symmetrize D).borelChromaticNumber with hInf | hFin
    · exact Or.inl hInf
    · obtain ⟨M, hM_meas, hM_chi, hM_dom⟩ :=
        exists_borel_dominating_borelChromaticNumber_le hBorel hLoc hFin hOut
      have : StandardBorelSpace (↑Mᶜ) := hM_meas.compl.standardBorel
      exact Or.inr (borelChromaticNumber_step_of_dominating hFin hM_meas hM_chi
        (ih (hBorel.induce Mᶜ) (hLoc.induce Mᶜ)
          (hasBoundedOutDegree_induce_compl_of_setEdist_le_one hOut hM_dom)))

/-- Finite-chromatic form of Palamourdas' theorem: if $D$ is a locally countable Borel directed
graph on a standard Borel space with $\chi_B(\tilde{D}) < \aleph_0$ and bounded out-degree $n$,
then $\chi_B(\tilde{D}) \le (n + 1)(n + 2) / 2$. -/
theorem borelChromaticNumber_le_of_lt_aleph0 {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hLoc : IsLocallyCountable D)
    (hFin : (symmetrize D).borelChromaticNumber < ℵ₀)
    (hOut : HasBoundedOutDegree D n) :
    (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) :=
  (borelChromaticNumber_infinite_or_le hBorel hLoc hOut).resolve_left (not_le_of_gt hFin)

end ArithmeticAndPatching

section FunctionalFamilyDichotomy

/-- On any standard Borel space $X$, the directed graph `ofFunctions f` generated by $n$
Borel measurable functions $f : \mathrm{Fin}\,n \to X \to X$ is a Borel directed graph. -/
theorem isBorel_ofFunctions_of_standardBorel {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ} {f : Fin n → X → X}
    (hf : ∀ i : Fin n, Measurable (f i)) : (ofFunctions f).IsBorel := by
  rw [RelDigraph.isBorel_iff]
  have heq : (ofFunctions f).edgeSet =
      ⋃ i : Fin n, {p : X × X | p.2 = f i p.1} ∩ {p : X × X | p.1 = p.2}ᶜ := by
    ext ⟨x, y⟩; simp [ofFunctions_def]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (measurable_snd.measurableSet_eq_of_standardBorel ((hf i).comp measurable_fst)).inter
      (measurable_fst.measurableSet_eq_of_standardBorel measurable_snd).compl

/-- **Palamourdas' dichotomy for finitely many Borel functions**: for any $n$ Borel measurable
functions $f : \mathrm{Fin}\,n \to X \to X$ on a standard Borel space $X$, the underlying graph of
`ofFunctions f` has Borel chromatic number either at least $\aleph_0$ or at most
$(n + 1)(n + 2) / 2$. -/
theorem borelChromaticNumber_ofFunctions_infinite_or_le {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ} {f : Fin n → X → X}
    (hf : ∀ i : Fin n, Measurable (f i)) :
    ℵ₀ ≤ (symmetrize (ofFunctions f)).borelChromaticNumber ∨
      (symmetrize (ofFunctions f)).borelChromaticNumber ≤
        ((n + 1) * (n + 2) / 2 : ℕ) :=
  borelChromaticNumber_infinite_or_le_of_hasBoundedOutDegree
    (isBorel_ofFunctions_of_standardBorel hf) (hasBoundedOutDegree_ofFunctions f)

end FunctionalFamilyDichotomy

section KernelObstruction

/-- If a Borel directed graph $D$ on a standard Borel space has finite Borel chromatic number,
bounded out-degree $n + 1$, and admits a Borel kernel $A$, then
$\chi_B(\tilde{D}) \le (n + 1)(n + 2) / 2 + 1$. -/
theorem borelChromaticNumber_le_of_isBorelKernel_of_hasBoundedOutDegree {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hFin : (symmetrize D).borelChromaticNumber < ℵ₀)
    (hOut : HasBoundedOutDegree D (n + 1)) {A : Set X} (hK : IsBorelKernel D A) :
    (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 + 1 : ℕ) := by
  have : StandardBorelSpace (↑Aᶜ) := hK.measurableSet.compl.standardBorel
  have hFinAc : (symmetrize (D.induce Aᶜ)).borelChromaticNumber < ℵ₀ := by
    rw [symmetrize_induce]
    exact ((symmetrize D).borelChromaticNumber_induce_le Aᶜ).trans_lt hFin
  refine borelChromaticNumber_le_add_of_measurableSet D hK.measurableSet ?_
    hK.isKernel.isIndependent.borelChromaticNumber_induce_le_one
  rw [← symmetrize_induce]
  exact (borelChromaticNumber_infinite_or_le_of_hasBoundedOutDegree (hBorel.induce Aᶜ)
    (hasBoundedOutDegree_induce_compl_of_setEdist_le_one hOut
      hK.isKernel.isBoundedGapRecurrent)).resolve_left (not_le_of_gt hFinAc)

/-- If a locally countable Borel directed graph $D$ on a standard Borel space has finite Borel
chromatic number, bounded out-degree $n + 1$, and admits a Borel kernel $A$, then
$\chi_B(\tilde{D}) \le (n + 1)(n + 2) / 2 + 1$. -/
theorem borelChromaticNumber_le_of_isBorelKernel {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X} {n : ℕ}
    (hBorel : D.IsBorel) (hLoc : IsLocallyCountable D)
    (hFin : (symmetrize D).borelChromaticNumber < ℵ₀)
    (hOut : HasBoundedOutDegree D (n + 1)) {A : Set X} (hK : IsBorelKernel D A) :
    (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 + 1 : ℕ) := by
  have : StandardBorelSpace (↑Aᶜ) := hK.measurableSet.compl.standardBorel
  have hFinAc : (symmetrize (D.induce Aᶜ)).borelChromaticNumber < ℵ₀ := by
    rw [symmetrize_induce]
    exact ((symmetrize D).borelChromaticNumber_induce_le Aᶜ).trans_lt hFin
  refine borelChromaticNumber_le_add_of_measurableSet D hK.measurableSet ?_
    hK.isKernel.isIndependent.borelChromaticNumber_induce_le_one
  rw [← symmetrize_induce]
  exact borelChromaticNumber_le_of_lt_aleph0 (hBorel.induce Aᶜ) (hLoc.induce Aᶜ) hFinAc
    (hasBoundedOutDegree_induce_compl_of_setEdist_le_one hOut hK.isKernel.isBoundedGapRecurrent)

/-- No Borel directed graph on a standard Borel space with bounded out-degree $2$ and Borel
chromatic number $5$ admits a Borel kernel. -/
theorem not_exists_isBorelKernel_of_hasBoundedOutDegree_two {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X}
    (hBorel : D.IsBorel) (hOut : HasBoundedOutDegree D 2)
    (hChi : (symmetrize D).borelChromaticNumber = 5) : ¬ ∃ A : Set X, IsBorelKernel D A := by
  rintro ⟨A, hK⟩
  have hFin : (symmetrize D).borelChromaticNumber < ℵ₀ := by rw [hChi]; norm_num
  have hle := borelChromaticNumber_le_of_isBorelKernel_of_hasBoundedOutDegree hBorel hFin hOut hK
  rw [hChi] at hle; norm_num at hle

/-- No locally countable Borel directed graph on a standard Borel space with bounded out-degree $2$
and Borel chromatic number $5$ admits a Borel kernel. -/
theorem not_exists_isBorelKernel_of_outDegree_two {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] {D : RelDigraph X}
    (hBorel : D.IsBorel) (hLoc : IsLocallyCountable D) (hOut : HasBoundedOutDegree D 2)
    (hChi : (symmetrize D).borelChromaticNumber = 5) : ¬ ∃ A : Set X, IsBorelKernel D A := by
  rintro ⟨A, hK⟩
  have hFin : (symmetrize D).borelChromaticNumber < ℵ₀ := by rw [hChi]; norm_num
  have hle := borelChromaticNumber_le_of_isBorelKernel hBorel hLoc hFin hOut hK
  rw [hChi] at hle; norm_num at hle

/-- Concrete instantiation of the Borel kernel chromatic obstruction on `regularTournament5`: the
regular $5$-tournament on `ZMod 5` (which has bounded out-degree $2$ and Borel chromatic number $5$)
admits no Borel kernel. -/
theorem not_exists_isBorelKernel_regularTournament5 :
    ¬ ∃ A : Set (ZMod 5), IsBorelKernel regularTournament5 A :=
  not_exists_isBorelKernel_of_outDegree_two isBorel_regularTournament5
    isLocallyCountable_regularTournament5 hasBoundedOutDegree_regularTournament5
    borelChromaticNumber_regularTournament5

end KernelObstruction

section FreeGroupBernoulliNonVacuity

/-- For every rank $n \in \mathbb{N}$, $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$ admits a
Borel quasi-kernel. -/
theorem exists_isBorelQuasiKernel_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ) :
    ∃ M : Set (bernoulliFreePart (FreeGroup (Fin n)) Bool),
      IsBorelQuasiKernel
        (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool (Set.range FreeGroup.of)) M := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  exact exists_isBorelQuasiKernel (isBorel_bernoulliFreeSchreierDigraph_freeGroupFin n)
    (isLocallyCountable_bernoulliFreeSchreierDigraph (finite_range FreeGroup.of))
    (borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0 n)

/-- For every rank $n \in \mathbb{N}$, $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$ admits a
$1$-dominating Borel vertex set whose induced subgraph has Borel chromatic number at most $n + 1$.
-/
theorem exists_borel_dominating_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ) :
    let D := bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool (Set.range FreeGroup.of)
    ∃ M : Set (bernoulliFreePart (FreeGroup (Fin n)) Bool),
      MeasurableSet M ∧ ((symmetrize D).induce M).borelChromaticNumber ≤ (n + 1 : ℕ) ∧
        ∀ x : bernoulliFreePart (FreeGroup (Fin n)) Bool, setEdist D x M ≤ 1 := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  exact exists_borel_dominating_borelChromaticNumber_le
    (isBorel_bernoulliFreeSchreierDigraph_freeGroupFin n)
    (isLocallyCountable_bernoulliFreeSchreierDigraph (finite_range FreeGroup.of))
    (borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0 n)
    (hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin n)

/-- Instantiation of Palamourdas' triangular-number chromatic bound on
$\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$. -/
theorem borelChromaticNumber_bernoulliFreeSchreier_freeGroupFin_le (n : ℕ) :
    (symmetrize (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
      (Set.range FreeGroup.of))).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  exact borelChromaticNumber_le_of_lt_aleph0
    (isBorel_bernoulliFreeSchreierDigraph_freeGroupFin n)
    (isLocallyCountable_bernoulliFreeSchreierDigraph (finite_range FreeGroup.of))
    (borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0 n)
    (hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin n)

/-- Joint intended-domain non-vacuity certificate on the uncountable free-group Bernoulli Schreier
digraph $\vec{F}(\mathbb{F}_n, S_n, 2^{\mathbb{F}_n})$ for $1 \le n$: the vertex space is
uncountable, the directed graph is irreflexive, Borel, locally countable, and uniformly of
out-degree $n$ with finite Borel chromatic number, and it admits a Borel quasi-kernel and an
$(n + 1)$-Borel-colorable $1$-dominating Borel set while satisfying the $(n + 1)(n + 2) / 2$ Borel
chromatic bound. -/
theorem nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin {n : ℕ} (hn : 1 ≤ n) :
    let X := bernoulliFreePart (FreeGroup (Fin n)) Bool
    let D := bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool (Set.range FreeGroup.of)
    ¬ Countable X ∧ D.IsIrrefl ∧ D.IsBorel ∧ IsLocallyCountable D ∧
      (∀ x : X, outDegree D x = n) ∧ HasBoundedOutDegree D n ∧
      (symmetrize D).borelChromaticNumber < ℵ₀ ∧ (∃ M : Set X, IsBorelQuasiKernel D M) ∧
      (∃ M : Set X, MeasurableSet M ∧ ((symmetrize D).induce M).borelChromaticNumber ≤ (n + 1 : ℕ) ∧
        ∀ x : X, setEdist D x M ≤ 1) ∧
      (symmetrize D).borelChromaticNumber ≤ ((n + 1) * (n + 2) / 2 : ℕ) :=
  ⟨not_countable_bernoulliFreePart_freeGroup_bool hn,
    isIrrefl_bernoulliFreeSchreierDigraph_freeGroupFin n,
    isBorel_bernoulliFreeSchreierDigraph_freeGroupFin n,
    isLocallyCountable_bernoulliFreeSchreierDigraph (finite_range FreeGroup.of),
    outDegree_bernoulliFreeSchreierDigraph_freeGroupFin n,
    hasBoundedOutDegree_bernoulliFreeSchreierDigraph_freeGroupFin n,
    borelChromaticNumber_bernoulliFreeSchreierDigraph_freeGroupFin_lt_aleph0 n,
    exists_isBorelQuasiKernel_bernoulliFreeSchreierDigraph_freeGroupFin n,
    exists_borel_dominating_bernoulliFreeSchreierDigraph_freeGroupFin n,
    borelChromaticNumber_bernoulliFreeSchreier_freeGroupFin_le n⟩

/-- Concrete non-abelian rank-$2$ non-vacuity witness on
$\vec{F}(\mathbb{F}_2, S_2, 2^{\mathbb{F}_2})$, certifying non-commutativity of $\mathbb{F}_2$
alongside uncountability, exact out-degree $2$, a Borel quasi-kernel, a $3$-Borel-colorable
$1$-dominating Borel set, and Borel chromatic bound $6$. -/
theorem nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin_two :
    let X := bernoulliFreePart (FreeGroup (Fin 2)) Bool
    let D := bernoulliFreeSchreierDigraph (FreeGroup (Fin 2)) Bool (Set.range FreeGroup.of)
    (∃ g₁ g₂ : FreeGroup (Fin 2), g₁ * g₂ ≠ g₂ * g₁) ∧ ¬ Countable X ∧
      D.IsIrrefl ∧ D.IsBorel ∧ IsLocallyCountable D ∧ (∀ x : X, outDegree D x = 2) ∧
      (∃ M : Set X, IsBorelQuasiKernel D M) ∧
      (∃ M : Set X, MeasurableSet M ∧ ((symmetrize D).induce M).borelChromaticNumber ≤ (3 : ℕ) ∧
        ∀ x : X, setEdist D x M ≤ 1) ∧
      (symmetrize D).borelChromaticNumber ≤ (6 : ℕ) := by
  obtain ⟨hUnc, hIrr, hBorel, hLoc, hDeg, -, -, hQK, hDom, hChi⟩ :=
    nonvacuity_bernoulliFreeSchreierDigraph_freeGroupFin (n := 2) (by omega)
  exact ⟨exists_mul_ne_freeGroup_fin (by omega), hUnc, hIrr, hBorel, hLoc, hDeg, hQK, hDom, hChi⟩

end FreeGroupBernoulliNonVacuity

end

end Papers.arxiv_2509_01948
