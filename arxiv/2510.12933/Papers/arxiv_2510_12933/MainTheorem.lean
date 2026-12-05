module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2510_12933.Defs
import Papers.arxiv_2510_12933.ThinSubspaces
import Papers.arxiv_2510_12933.ThickSubspaces
import PaperLib.Probability.DiscreteRandomMatrix.Singularity
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Main Corank Bound for Random $\{\pm 1\}$-Matrices

Formalization of Theorem 1.1 (`thm:main`, `draft.tex:185`, proof lines 229–256) of *On random
matrices with large corank* (`arXiv:2510.12933v1`).

## Main declarations

- `main_corank_bound`: for $1 \le k \le n$ and any $n \times n$ i.i.d. Rademacher matrix $M$
  (`IsIIDMatrix P M TauCeti.Probability.rademacherMeasure`),
  $\mathbf{P}[\mathrm{rank}(M) \le n - k] \le \exp(-c n k)$ for an absolute constant $c > 0$.
- `main_corank_bound_canonical`: specialization of `main_corank_bound` to the canonical product
  measure `iidMatrixMeasure n TauCeti.Probability.rademacherMeasure` and `iidMatrixVar n`.

## Axiom profile

Both declarations use the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
together with the allowlisted `PaperLib.Meta.megatheoremAx` pillar via
`ProbabilityTheory.bourgain_vu_wood_singularity_bound_half` (Bourgain–Vu–Wood 2010, *J. Funct.
Anal.* 258(2), 559–603, Theorem 1.4 / Corollary 3.3), used in the bounded-$k$, large-$n$ regime.
The large-$k$ regime (`thin_subspaces_prob_le` and `thick_subspaces_prob_le`) and small-$n$
upper-triangular witness (`fullRank_upperTri_pmOne`) are proved under standard Lean axioms.

## Source correspondence

- `draft.tex`:
  - `thm:main` (lines 185–188, proof lines 229–256):
    `main_corank_bound`, `main_corank_bound_canonical`.

## Formalization notes

Minor typo at `draft.tex:252`: `(1 - 2p)^{nk/2}` appears instead of `(1 - p)^{nk/2}` from Claim 2.2
(`clm:thin`); proved directly using `max (1 - p) γ` (logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section MainCorankTheorem

private noncomputable def qOfReal (x : ℝ) : ℚ :=
  if x = 1 then 1 else if x = -1 then -1 else 0

private lemma measurable_qOfReal : Measurable qOfReal := by
  refine Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const ?_
  exact Measurable.ite (measurableSet_singleton (-1 : ℝ)) measurable_const measurable_const

private lemma ratCast_qOfReal {x : ℝ} (hx : x = -1 ∨ x = 1) : ((qOfReal x : ℚ) : ℝ) = x := by
  rcases hx with rfl | rfl
  · norm_num [qOfReal]
  · norm_num [qOfReal]

private lemma map_qOfReal_rademacherMeasure :
    TauCeti.Probability.rademacherMeasure.map qOfReal = lazyRademacherRatMeasure (1 / 2) := by
  rw [← lazyRademacherMeasure_half]
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [Measure.map_apply measurable_qOfReal (measurableSet_singleton q)]
  rcases eq_or_ne q 1 with rfl | hq1
  · have hpre : qOfReal ⁻¹' {(1 : ℚ)} = {1} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, qOfReal]
      split_ifs with h1 h2
      · simp [h1]
      · norm_num [h2]
      · simp [h1]
    rw [hpre, lazyRademacherMeasure_singleton_one, lazyRademacherRatMeasure_singleton_one]
  · rcases eq_or_ne q (-1) with rfl | hqn1
    · have hpre : qOfReal ⁻¹' {(-1 : ℚ)} = {-1} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, qOfReal]
        split_ifs with h1 h2
        · norm_num [h1]
        · simp [h2]
        · simp [h2]
      rw [hpre, lazyRademacherMeasure_singleton_neg_one,
        lazyRademacherRatMeasure_singleton_neg_one]
    · rcases eq_or_ne q 0 with rfl | hq0
      · have hpre : qOfReal ⁻¹' {(0 : ℚ)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
          ext x
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_insert_iff, qOfReal]
          split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · simp [h1, h2]
        have hcompl : lazyRademacherMeasure (1 / 2) ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
          have hm : MeasurableSet (({(-1 : ℝ), 1} : Set ℝ)ᶜ) :=
            ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1)).compl
          rw [lazyRademacherMeasure_def]
          simp [Measure.dirac_apply' _ hm]
        rw [hpre, hcompl, lazyRademacherRatMeasure_singleton_zero]
        norm_num
      · have hpre : qOfReal ⁻¹' {q} = ∅ := by
          ext x
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, qOfReal]
          split_ifs
          · exact hq1.symm
          · exact hqn1.symm
          · exact hq0.symm
        rw [hpre, measure_empty, lazyRademacherRatMeasure_singleton_of_ne _ hq1 hqn1 hq0]

private lemma measureReal_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (E G : Set α) (hG : MeasurableSet G)
    (hG0 : μ Gᶜ = 0) :
    μ.real E = μ.real (E ∩ G) := by
  have hdiff : μ (E \ G) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hG0
  have h := measure_inter_add_sdiff (μ := μ) E hG
  rw [hdiff, add_zero] at h
  rw [Measure.real_def, Measure.real_def, ← h]

private lemma fullRank_upperTri_pmOne (n : ℕ) :
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then 1 else -1
    (∀ i j, A i j = -1 ∨ A i j = 1) ∧ Matrix.rank A = n := by
  intro A
  refine ⟨fun i j ↦ by dsimp [A]; split_ifs <;> simp, ?_⟩
  suffices hrank : Matrix.rank A = Fintype.card (Fin n) by
    simpa only [Fintype.card_fin] using hrank
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  refine (injective_iff_map_eq_zero A.mulVecLin).mpr fun v hv ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; ext i; exact i.elim0
  have hv_zero : ∀ i : Fin n, (∑ j : Fin n, A i j * v j) = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hv i
  have hv_init : ∀ m : ℕ, (hm : m + 1 < n) → v ⟨m, by omega⟩ = 0 := by
    intro m hm
    have hsub := congrArg₂ (· - ·) (hv_zero ⟨m, by omega⟩) (hv_zero ⟨m + 1, hm⟩)
    rw [sub_zero, ← Finset.sum_sub_distrib] at hsub
    have hsingle : (∑ j : Fin n, (A ⟨m, by omega⟩ j * v j - A ⟨m + 1, hm⟩ j * v j)) =
        2 * v ⟨m, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨m, by omega⟩]
      · simp [A]; ring
      · intro j _ hj
        have hjm : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        dsimp [A]
        split_ifs <;> try omega
        · ring
        · ring
      · intro hmem; exfalso; exact hmem (Finset.mem_univ _)
    rw [hsingle] at hsub
    linarith
  have hv_last : v ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩ = 0 := by
    have h0 := hv_zero ⟨0, Nat.pos_of_ne_zero hn0⟩
    have hsum : (∑ j : Fin n, A ⟨0, Nat.pos_of_ne_zero hn0⟩ j * v j) =
        v ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩ := by
      rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩]
      · simp [A]
      · intro j _ hj
        have hj_lt : (j : ℕ) + 1 < n := by
          have := j.isLt
          have hne : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h)
          omega
        rw [hv_init (j : ℕ) hj_lt, mul_zero]
      · intro hmem; exfalso; exact hmem (Finset.mem_univ _)
    linarith
  ext j
  by_cases hj : (j : ℕ) + 1 < n
  · exact hv_init (j : ℕ) hj
  · have hjeq : j = ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩ := by
      ext; dsimp; have := j.isLt; omega
    simpa [hjeq] using hv_last

/-- **Theorem 1.1 (`thm:main`, `draft.tex:185`)**: there exists an absolute constant $c > 0$ such
that for every $1 \le k \le n$, every probability space $(\Omega, P)$, and every $n \times n$
random matrix $M$ with independent uniformly random $\{\pm 1\}$-entries
(`IsIIDMatrix P M TauCeti.Probability.rademacherMeasure`),
$\mathbf{P}[\mathrm{rank}(M) \le n - k] \le \exp(-c n k)$. -/
theorem main_corank_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n k : ℕ}, 1 ≤ k → k ≤ n →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ},
          IsIIDMatrix P M TauCeti.Probability.rademacherMeasure →
          P.real {ω | Matrix.rank (M ω) ≤ n - k} ≤ Real.exp (-c * (n : ℝ) * (k : ℝ)) := by
  obtain ⟨γ, k₀, hγ0, hγ1, hk₀, hthick⟩ := thick_subspaces_prob_le.{u}
  obtain ⟨δ, n₀, hδ0, hδ1, hn₀, hbvw⟩ := bourgain_vu_wood_singularity_bound_half.{u}
  let p : ℝ := 1 / 32
  have hp0 : 0 < p := by norm_num
  have hp32 : p ≤ 1 / 32 := le_rfl
  let δ₀ : ℝ := max (1 - p) γ
  have hδ₀_pos : 0 < δ₀ := lt_max_of_lt_left (by norm_num [p])
  have hδ₀_lt : δ₀ < 1 := max_lt (by norm_num [p]) hγ1
  let α : ℝ := (-Real.log δ₀) / 2
  have hα_pos : 0 < α := div_pos (neg_pos.mpr (Real.log_neg hδ₀_pos hδ₀_lt)) (by norm_num)
  let K₁ : ℕ := max k₀ (Nat.ceil (10 / α) + 1)
  have hk₀_le : k₀ ≤ K₁ := le_max_left _ _
  have hK₁_pos : 1 ≤ K₁ := hk₀.trans hk₀_le
  have hK₁_α : 10 ≤ α * (K₁ : ℝ) := by
    have hceil : 10 / α ≤ (Nat.ceil (10 / α) : ℝ) := Nat.le_ceil _
    have hK : (Nat.ceil (10 / α) : ℝ) ≤ (K₁ : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (le_max_right k₀ _)
    calc (10 : ℝ) = α * (10 / α) := by field_simp [hα_pos.ne']
      _ ≤ α * (K₁ : ℝ) := mul_le_mul_of_nonneg_left (hceil.trans hK) hα_pos.le
  let β : ℝ := (-Real.log δ) / (K₁ : ℝ)
  have hβ_pos : 0 < β :=
    div_pos (neg_pos.mpr (Real.log_neg hδ0 hδ1)) (Nat.cast_pos.mpr hK₁_pos)
  let p₀ : ℝ := (1 / 2 : ℝ) ^ (n₀ * n₀)
  have hp₀_pos : 0 < p₀ := by positivity
  let c₂ : ℝ := p₀ / ((n₀ * n₀ : ℕ) : ℝ)
  have hc₂_pos : 0 < c₂ :=
    div_pos hp₀_pos (Nat.cast_pos.mpr (Nat.mul_pos hn₀ hn₀))
  let c : ℝ := min (α / 2) (min β c₂)
  have hc_pos : 0 < c := lt_min (by linarith) (lt_min hβ_pos hc₂_pos)
  refine ⟨c, hc_pos, ?_⟩
  intro Ω _ P _ n k hk1 hkn M hM
  have hn1 : 1 ≤ n := hk1.trans hkn
  by_cases hk_big : K₁ ≤ k
  · have hX_meas : ∀ j i : Fin n, Measurable (fun ω ↦ qOfReal (M ω i j)) := fun j i ↦
      measurable_qOfReal.comp (hM.measurable_entry i j)
    let X : Fin n → Ω → (Fin n → ℚ) := fun j ω i ↦ qOfReal (M ω i j)
    have hX_vec_meas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_iff.mpr (hX_meas j)
    have hX_law : ∀ j, P.map (X j) = lazyRademacherVecLaw n (1 / 2) := by
      intro j
      have hj_indep : iIndepFun (fun i ω ↦ qOfReal (M ω i j)) P :=
        (hM.col j).indep_coords.comp (fun _ ↦ qOfReal) (fun _ ↦ measurable_qOfReal)
      rw [lazyRademacherVecLaw_def]
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply (hX_vec_meas j) (MeasurableSet.univ_pi hs)]
      have hpre : X j ⁻¹' Set.pi Set.univ s =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ qOfReal (M ω i j)) ⁻¹' s i := by
        ext ω; simp [X]
      rw [hpre, hj_indep.measure_inter_preimage_eq_mul Finset.univ (fun i _ ↦ hs i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply (hX_meas j i) (hs i),
        show P.map (fun ω ↦ qOfReal (M ω i j)) = (P.map (fun ω ↦ M ω i j)).map qOfReal from
          (Measure.map_map measurable_qOfReal (hM.measurable_entry i j)).symm,
        hM.map_entry i j, map_qOfReal_rademacherMeasure]
    have hX_indep : iIndepFun X P := by
      let S_pi : Set (Set (Fin n → ℚ)) :=
        (fun s : Fin n → Set ℚ ↦ Set.pi Set.univ s) ''
          {s : Fin n → Set ℚ | ∀ i, MeasurableSet (s i)}
      have hpi_gen : (MeasurableSpace.pi : MeasurableSpace (Fin n → ℚ)) =
          MeasurableSpace.generateFrom S_pi := by
        refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
        · refine iSup_le fun i s hs ↦ ?_
          rcases hs with ⟨U, hU, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨Function.update (fun _ ↦ Set.univ) i U,
              fun i' ↦ by
                by_cases hi' : i' = i
                · subst hi'; exact hU
                · simp [hi'], ?_⟩
          ext v; simp [Function.update_apply]
        · rintro _ ⟨s, hs, rfl⟩
          exact MeasurableSet.univ_pi hs
      let piFamily : Fin n → Set (Set Ω) := fun j ↦ (fun B ↦ X j ⁻¹' B) '' S_pi
      have hpi_isPi : ∀ j, IsPiSystem (piFamily j) := by
        rintro j _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ _
        refine ⟨Set.pi Set.univ (fun i ↦ s i ∩ t i),
          ⟨fun i ↦ s i ∩ t i, fun i ↦ (hs i).inter (ht i), rfl⟩, ?_⟩
        ext ω; simp [forall_and]
      have hpi_gen_comap : ∀ j : Fin n,
          (MeasurableSpace.pi : MeasurableSpace (Fin n → ℚ)).comap (X j) =
            MeasurableSpace.generateFrom (piFamily j) := fun j ↦ by
        rw [hpi_gen, MeasurableSpace.comap_generateFrom]
      have hpi_indep : iIndepSets piFamily P := by
        rw [iIndepSets_iff]
        intro J f hf
        classical
        have hchoice : ∀ j : J, ∃ s : Fin n → Set ℚ,
            (∀ i, MeasurableSet (s i)) ∧ f j.1 = X j.1 ⁻¹' Set.pi Set.univ s := fun j ↦ by
          obtain ⟨B, ⟨s, hs, rfl⟩, hBf⟩ := hf j.1 j.2
          exact ⟨s, hs, hBf.symm⟩
        let s : Fin n → Fin n → Set ℚ := fun j ↦
          if hj : j ∈ J then Classical.choose (hchoice ⟨j, hj⟩) else fun _ ↦ Set.univ
        have hs_meas : ∀ j i, MeasurableSet (s j i) := fun j i ↦ by
          dsimp [s]
          split_ifs with hj
          · exact (Classical.choose_spec (hchoice ⟨j, hj⟩)).1 i
          · exact MeasurableSet.univ
        have hf_eq : ∀ j ∈ J, f j = X j ⁻¹' Set.pi Set.univ (s j) := fun j hj ↦ by
          dsimp [s]
          rw [dite_eq_left hj]
          exact (Classical.choose_spec (hchoice ⟨j, hj⟩)).2
        have hinter : (⋂ j ∈ J, f j) =
            ⋂ ij ∈ (Finset.univ : Finset (Fin n)) ×ˢ J,
              (fun ω ↦ M ω ij.1 ij.2) ⁻¹' (qOfReal ⁻¹' s ij.2 ij.1) := by
          ext ω
          simp only [mem_iInter, mem_preimage, Finset.mem_product, Finset.mem_univ]
          constructor
          · intro hω ij hij
            have hmem : ω ∈ X ij.2 ⁻¹' Set.pi Set.univ (s ij.2) :=
              hf_eq ij.2 hij.2 ▸ hω ij.2 hij.2
            exact mem_univ_pi.mp hmem ij.1
          · intro hω j hj
            rw [hf_eq j hj, mem_preimage, mem_univ_pi]
            intro i
            exact hω (i, j) ⟨trivial, hj⟩
        rw [hinter, hM.indep_entries.measure_inter_preimage_eq_mul
          ((Finset.univ : Finset (Fin n)) ×ˢ J)
          (fun ij _ ↦ measurable_qOfReal (hs_meas ij.2 ij.1)),
          Finset.prod_product_right]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_indep : iIndepFun (fun i ω ↦ qOfReal (M ω i j)) P :=
          (hM.col j).indep_coords.comp (fun _ ↦ qOfReal) (fun _ ↦ measurable_qOfReal)
        have hcol_inter : f j =
            ⋂ i ∈ (Finset.univ : Finset (Fin n)),
              (fun ω ↦ qOfReal (M ω i j)) ⁻¹' s j i := by
          rw [hf_eq j hj]
          ext ω; simp [X]
        rw [hcol_inter, hj_indep.measure_inter_preimage_eq_mul Finset.univ
          (fun i _ ↦ hs_meas j i)]
        rfl
      exact iIndepSets.iIndep (fun j ↦ (hX_vec_meas j).comap_le) piFamily hpi_isPi
        hpi_gen_comap hpi_indep
    let G_pm1 : Set Ω := {ω | ∀ i j : Fin n, M ω i j = -1 ∨ M ω i j = 1}
    have hG_meas : MeasurableSet G_pm1 := by
      have heq : G_pm1 =
          ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
            (fun ω ↦ M ω ij.1 ij.2) ⁻¹' ({(-1 : ℝ), 1} : Set ℝ) := by
        ext ω; simp [G_pm1]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun ij _ ↦
        (hM.measurable_entry ij.1 ij.2)
          ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1))
    have hG_compl_null : P G_pm1ᶜ = 0 := by
      have hsub : G_pm1ᶜ ⊆ ⋃ ij : Fin n × Fin n,
          (fun ω ↦ M ω ij.1 ij.2) ⁻¹' ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
        intro ω hω
        simp only [G_pm1, mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion,
          mem_preimage] at hω ⊢
        rcases hω with ⟨i, j, hij⟩
        exact ⟨(i, j), hij⟩
      refine measure_mono_null hsub (measure_iUnion_null fun ij ↦ ?_)
      have hm_compl : MeasurableSet (({(-1 : ℝ), 1} : Set ℝ)ᶜ) :=
        ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1)).compl
      rw [← Measure.map_apply (hM.measurable_entry ij.1 ij.2) hm_compl, hM.map_entry ij.1 ij.2,
        ← lazyRademacherMeasure_half, lazyRademacherMeasure_def]
      simp [Measure.dirac_apply' _ hm_compl]
    have hrank_eq : ∀ ω ∈ G_pm1,
        Matrix.rank (M ω) = Module.finrank ℚ (Submodule.span ℚ (Set.range fun j ↦ X j ω)) := by
      intro ω hω
      let Q : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j ↦ qOfReal (M ω i j)
      have hQM : Q.map (Rat.cast : ℚ → ℝ) = M ω := by
        ext i j
        exact ratCast_qOfReal (hω i j)
      rw [← hQM, matrix_rank_rat_cast_eq Q, Matrix.rank_eq_finrank_span_cols]
      rfl
    have hcov : {ω | Matrix.rank (M ω) ≤ n - k} ∩ G_pm1 ⊆
        ⋃ k' ∈ Finset.Icc k n,
          {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} ∪
          {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p} := by
      rintro ω ⟨hω_rank, hω_G⟩
      have hfin_le_nk : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j ↦ X j ω)) ≤ n - k :=
        hrank_eq ω hω_G ▸ hω_rank
      have hfin_le_n : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j ↦ X j ω)) ≤ n := by
        simpa [Module.finrank_pi] using
          Submodule.finrank_le (Submodule.span ℚ (Set.range fun j ↦ X j ω))
      let k' : ℕ := n - Module.finrank ℚ (Submodule.span ℚ (Set.range fun j ↦ X j ω))
      have hk'_mem : k' ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
      have hk'_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j ↦ X j ω)) = n - k' := by
        dsimp [k']; omega
      refine Set.mem_iUnion₂.mpr ⟨k', hk'_mem, ?_⟩
      have hmem_codim : Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ codimSubspaces n k' :=
        (mem_codimSubspaces_iff n k' _).mpr hk'_eq
      rw [codimSubspaces_eq_union_thin_thick n k' p] at hmem_codim
      exact hmem_codim
    have hterm_le : ∀ k' ∈ Finset.Icc k n,
        P.real ({ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} ∪
          {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p}) ≤
        2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ)) := by
      intro k' hk'
      have hk_k' : k ≤ k' := (Finset.mem_Icc.mp hk').1
      have hk'_n : k' ≤ n := (Finset.mem_Icc.mp hk').2
      have hthin_k' := thin_subspaces_prob_le.{u} P (p := p) hk'_n (by norm_num)
        hX_vec_meas hX_indep hX_law
      have hthick_k' := hthick P (hk₀_le.trans (hk_big.trans hk_k')) hk'_n hp0 hp32
        hX_vec_meas hX_indep hX_law
      have hpow_exp : ∀ {x : ℝ}, 0 < x → x ≤ δ₀ →
          x ^ ((n * k' : ℝ) / 2) ≤ Real.exp (-α * (n : ℝ) * (k : ℝ)) := by
        intro x hx0 hx_le
        have h1 : x ^ ((n * k' : ℝ) / 2) ≤ δ₀ ^ ((n * k' : ℝ) / 2) :=
          Real.rpow_le_rpow hx0.le hx_le (by positivity)
        have h2 : δ₀ ^ ((n * k' : ℝ) / 2) = Real.exp (Real.log δ₀ * ((n * k' : ℝ) / 2)) :=
          Real.rpow_def_of_pos hδ₀_pos _
        have hlog : Real.log δ₀ = -2 * α := by dsimp [α]; ring
        have hkk' : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk_k'
        refine h1.trans (h2 ▸ Real.exp_le_exp.mpr ?_)
        rw [hlog]
        have hle_nk : (n : ℝ) * (k : ℝ) ≤ (n : ℝ) * (k' : ℝ) :=
          mul_le_mul_of_nonneg_left hkk' (by positivity)
        nlinarith [hα_pos]
      have h1p_exp : (1 - p) ^ ((n * k' : ℝ) / 2) ≤ Real.exp (-α * (n : ℝ) * (k : ℝ)) :=
        hpow_exp (by norm_num [p]) (le_max_left _ _)
      have hγ_exp : γ ^ ((n * k' : ℝ) / 2) ≤ Real.exp (-α * (n : ℝ) * (k : ℝ)) :=
        hpow_exp hγ0 (le_max_right _ _)
      have hthin_le :
          P.real {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} ≤
            (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ)) := by
        have hc1 : (2 : ℝ) ^ n ≤ (n : ℝ) * (2 : ℝ) ^ (2 * n) := by
          have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
            _ ≤ (n : ℝ) * (2 : ℝ) ^ (2 * n) :=
                mul_le_mul hn_real h2n (by positivity) (by positivity)
        calc P.real {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p}
            ≤ (2 : ℝ) ^ n * (1 - p) ^ ((n * k' : ℝ) / 2) := hthin_k'
          _ ≤ ((n : ℝ) * (2 : ℝ) ^ (2 * n)) * Real.exp (-α * (n : ℝ) * (k : ℝ)) :=
              mul_le_mul hc1 h1p_exp (by positivity) (by positivity)
      have hthick_le :
          P.real {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p} ≤
            (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ)) :=
        hthick_k'.trans (mul_le_mul_of_nonneg_left hγ_exp (by positivity))
      calc P.real ({ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} ∪
            {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p})
          ≤ P.real {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} +
              P.real {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p} :=
            measureReal_union_le _ _
        _ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ)) := by linarith
    have hprob_inter :
        P.real {ω | Matrix.rank (M ω) ≤ n - k} =
          P.real ({ω | Matrix.rank (M ω) ≤ n - k} ∩ G_pm1) :=
      measureReal_inter_eq_of_compl_null _ G_pm1 hG_meas hG_compl_null
    have hIcc_card : ((Finset.Icc k n).card : ℝ) ≤ n := by
      have hle : (Finset.Icc k n).card ≤ n := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast hle
    have hpoly_exp : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) ≤
        Real.exp ((α / 2) * (n : ℝ) * (k : ℝ)) := by
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2_le_expn : (2 : ℝ) ≤ Real.exp (n : ℝ) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h1.trans (Real.exp_le_exp.mpr hn_real)
      have hn2_le_exp : (n : ℝ) ^ 2 ≤ Real.exp (2 * (n : ℝ)) := by
        have h1 : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc (n : ℝ) ^ 2 ≤ (Real.exp (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h4n_le_exp : (2 : ℝ) ^ (2 * n) ≤ Real.exp (2 * (n : ℝ)) := by
        have h4 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
        have h4_exp2 : (2 : ℝ) ^ 2 ≤ Real.exp 2 := by
          simpa [← Real.exp_nat_mul] using h4
        calc (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul]
          _ ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by positivity) h4_exp2 n
          _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have h5n : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) ≤ Real.exp (5 * (n : ℝ)) := by
        calc 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n)
            ≤ Real.exp (n : ℝ) * Real.exp (2 * (n : ℝ)) * Real.exp (2 * (n : ℝ)) := by
              refine mul_le_mul (mul_le_mul h2_le_expn hn2_le_exp (by positivity) (by positivity))
                h4n_le_exp (by positivity) (by positivity)
          _ = Real.exp (5 * (n : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      refine h5n.trans (Real.exp_le_exp.mpr ?_)
      have hK_k : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
      have h5_ak : (5 : ℝ) ≤ (α / 2) * (k : ℝ) := by
        nlinarith [hK₁_α, hα_pos]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    calc P.real {ω | Matrix.rank (M ω) ≤ n - k}
        = P.real ({ω | Matrix.rank (M ω) ≤ n - k} ∩ G_pm1) := hprob_inter
      _ ≤ ∑ k' ∈ Finset.Icc k n,
            P.real ({ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thinSubspaces n k' p} ∪
              {ω | Submodule.span ℚ (Set.range fun j ↦ X j ω) ∈ thickSubspaces n k' p}) :=
          (measureReal_mono hcov (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le (Finset.Icc k n) _)
      _ ≤ ∑ _ ∈ Finset.Icc k n,
            (2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc k n).card : ℝ) *
            (2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ))) := by simp
      _ ≤ (n : ℝ) * (2 * (n : ℝ) * (2 : ℝ) ^ (2 * n) * Real.exp (-α * (n : ℝ) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hIcc_card (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n)) * Real.exp (-α * (n : ℝ) * (k : ℝ)) := by ring
      _ ≤ Real.exp ((α / 2) * (n : ℝ) * (k : ℝ)) * Real.exp (-α * (n : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_exp (Real.exp_nonneg _)
      _ = Real.exp (-(α / 2) * (n : ℝ) * (k : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c * (n : ℝ) * (k : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hc_a : c ≤ α / 2 := min_le_left _ _
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) by positivity]
  · push Not at hk_big
    by_cases hn_big : n₀ ≤ n
    · have hhalf : maxPointMass TauCeti.Probability.rademacherMeasure ≤ 1 / 2 := by
        rw [← lazyRademacherMeasure_half,
          maxPointMass_lazyRademacherMeasure (by norm_num) (le_refl _)]
        norm_num
      have hdet := hbvw P hn_big le_rfl (hM.isIndepBoundedMatrix hhalf)
      have hsub : {ω | Matrix.rank (M ω) ≤ n - k} ⊆ {ω | (M ω).det = 0} := by
        intro ω hω
        have h1 : Matrix.rank (M ω) ≤ n - k := hω
        exact (matrix_det_eq_zero_iff_rank_lt (M ω)).mpr (by omega)
      have hle_exp : δ ^ n ≤ Real.exp (-c * (n : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast δ n, Real.rpow_def_of_pos hδ0]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log δ = -β * (K₁ : ℝ) := by
          dsimp [β]; field_simp [(Nat.cast_pos.mpr hK₁_pos).ne']
        have hcβ : c ≤ β := (min_le_right _ _).trans (min_le_left _ _)
        have hkn1 : (k : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hk_big.le
        have hmul : (n : ℝ) * (c * (k : ℝ)) ≤ (n : ℝ) * (β * (K₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcβ hkn1 (by positivity) hβ_pos.le) (by positivity)
        rw [hlog]
        linarith
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hdet.trans hle_exp)
    · push Not at hn_big
      obtain ⟨hA_pm, hA_rank⟩ := fullRank_upperTri_pmOne n
      let A : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then 1 else -1
      have hdisj : Disjoint {ω | Matrix.rank (M ω) ≤ n - k} {ω | M ω = A} := by
        refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
        change Matrix.rank (M ω) ≤ n - k at h1
        rw [h2] at h1
        rw [hA_rank] at h1
        omega
      have hmeas_A : MeasurableSet {ω | M ω = A} := by
        have heq : {ω | M ω = A} =
            ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
              (fun ω ↦ M ω ij.1 ij.2) ⁻¹' {A ij.1 ij.2} := by
          ext ω; simp [Matrix.ext_iff]
        rw [heq]
        exact Finset.measurableSet_biInter _ fun ij _ ↦
          (hM.measurable_entry ij.1 ij.2) (measurableSet_singleton _)
      have hprob_A : P.real {ω | M ω = A} = (1 / 2 : ℝ) ^ (n * n) := by
        have heq : {ω | M ω = A} =
            ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
              (fun ω ↦ M ω ij.1 ij.2) ⁻¹' {A ij.1 ij.2} := by
          ext ω; simp [Matrix.ext_iff]
        have hmeas_sing : ∀ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
            MeasurableSet ({A ij.1 ij.2} : Set ℝ) := fun _ _ ↦ measurableSet_singleton _
        have hP_enn : P {ω | M ω = A} = (1 / 2 : ℝ≥0∞) ^ (n * n) := by
          rw [heq, hM.indep_entries.measure_inter_preimage_eq_mul Finset.univ hmeas_sing]
          have hterm : ∀ ij : Fin n × Fin n,
              P ((fun ω ↦ M ω ij.1 ij.2) ⁻¹' {A ij.1 ij.2}) = (1 / 2 : ℝ≥0∞) := fun ij ↦ by
            rw [← Measure.map_apply (hM.measurable_entry ij.1 ij.2) (measurableSet_singleton _),
              hM.map_entry ij.1 ij.2, TauCeti.Probability.rademacherMeasure_singleton]
            have hval : A ij.1 ij.2 = -1 ∨ A ij.1 ij.2 = 1 := hA_pm ij.1 ij.2
            rcases hval with h | h <;> rw [h] <;> norm_num
          rw [Finset.prod_congr rfl fun ij _ ↦ hterm ij, Finset.prod_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin]
        simp [Measure.real, hP_enn]
      have hle_compl :
          P.real {ω | Matrix.rank (M ω) ≤ n - k} ≤ 1 - (1 / 2 : ℝ) ^ (n * n) := by
        have hsub : {ω | Matrix.rank (M ω) ≤ n - k} ⊆ {ω | M ω = A}ᶜ :=
          hdisj.subset_compl_right
        have hcompl : P.real {ω | M ω = A}ᶜ = 1 - P.real {ω | M ω = A} := by
          linarith [measureReal_add_measureReal_compl (μ := P) hmeas_A, probReal_univ (μ := P)]
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq (by rw [hcompl, hprob_A])
      have hp₀_le : p₀ ≤ (1 / 2 : ℝ) ^ (n * n) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul hn_big.le hn_big.le)
      have h1_sub : 1 - (1 / 2 : ℝ) ^ (n * n) ≤ Real.exp (-p₀) :=
        (by linarith : 1 - (1 / 2 : ℝ) ^ (n * n) ≤ 1 - p₀).trans
          (by linarith [Real.add_one_le_exp (-p₀)])
      have hexp_le : Real.exp (-p₀) ≤ Real.exp (-c * (n : ℝ) * (k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hc_c₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
        have hnk_le : (n : ℝ) * (k : ℝ) ≤ ((n₀ * n₀ : ℕ) : ℝ) := by
          have : n * k ≤ n₀ * n₀ := Nat.mul_le_mul hn_big.le (hkn.trans hn_big.le)
          exact_mod_cast this
        calc -p₀ = -(c₂ * ((n₀ * n₀ : ℕ) : ℝ)) := by
              dsimp [c₂]; field_simp [(Nat.cast_pos.mpr (Nat.mul_pos hn₀ hn₀)).ne']
          _ ≤ -(c₂ * ((n : ℝ) * (k : ℝ))) :=
              neg_le_neg (mul_le_mul_of_nonneg_left hnk_le hc₂_pos.le)
          _ ≤ -(c * ((n : ℝ) * (k : ℝ))) :=
              neg_le_neg (mul_le_mul_of_nonneg_right hc_c₂ (by positivity))
          _ = -c * (n : ℝ) * (k : ℝ) := by ring
      exact hle_compl.trans (h1_sub.trans hexp_le)

/-- Canonical product-measure specialization of **Theorem 1.1 (`thm:main`)** to `iidMatrixMeasure`
and `iidMatrixVar`. -/
theorem main_corank_bound_canonical :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
        (iidMatrixMeasure n TauCeti.Probability.rademacherMeasure).real
          {ω | Matrix.rank (iidMatrixVar n ω) ≤ n - k} ≤
          Real.exp (-c * (n : ℝ) * (k : ℝ)) := by
  obtain ⟨c, hc, hbound⟩ := main_corank_bound
  exact ⟨c, hc, fun hk1 hkn ↦
    hbound (iidMatrixMeasure _ TauCeti.Probability.rademacherMeasure) hk1 hkn
      (isIIDMatrix_iidMatrixMeasure _ TauCeti.Probability.rademacherMeasure)⟩

end MainCorankTheorem

end Papers.arxiv_2510_12933
