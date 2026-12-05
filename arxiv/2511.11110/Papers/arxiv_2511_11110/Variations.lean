module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2511_11110.HardyKrause
public import TauCeti.Analysis.BoxIntegral.Examples.GaugeFTC

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth Hardy-Krause Variation Integral Formula and Sharpness Witness

This module establishes the integral representation of Vitali and Hardy-Krause variations for
functions with continuous mixed partial derivatives on `[s, t]` under standard Lean axioms,
deduces `MemBVHK` for smooth exponential linear benchmarks across arbitrary dimension `N`, and
constructs a bivariate oscillatory witness demonstrating sharpness of lower-order mixed partial
regularity. Also re-exports `Partitions` and `HardyKrause` so downstream modules obtain the full
partition and bounded-variation API from `Papers.arxiv_2511_11110.Variations`.

## Main declarations

* `Papers.arxiv_2511_11110.subBoxSplice`, `Papers.arxiv_2511_11110.subBoxIcc`, and
  `Papers.arxiv_2511_11110.subBoxSetIntegral`: coordinate-subset Lebesgue integration over
  `∏_{m ∈ v} [s m, t m]` with `-v` anchored at `z`, with finite-cell additivity
  (`sum_subBoxSetIntegral_cells`) and iterated multivariate fundamental theorem of calculus
  (`subRectIncrement_eq_subBoxSetIntegral_mixedPartial`).
* `Papers.arxiv_2511_11110.eSubVitaliVariation_eq_ofReal_subBoxSetIntegral_abs_mixedPartial`,
  `Papers.arxiv_2511_11110.HasContMixedPartialsOn.memBVHK`,
  `Papers.arxiv_2511_11110.hkVariation_eq_sum_integral_abs_mixedPartial`, and
  `Papers.arxiv_2511_11110.vitaliVariation_eq_integral_abs_mixedPartial`: integral formulas for
  sub-Vitali, Hardy-Krause, and full-dimensional Vitali variations under
  `HasContMixedPartialsOn`, plus `memBVHK_exp_linear`.
* `Papers.arxiv_2511_11110.oscillatorySnd2D` and
  `Papers.arxiv_2511_11110.not_memBVHK_snd_oscillatoryPrimitive`: continuous bivariate witness
  with everywhere-existing first partials and identically zero second-order mixed partials in both
  orders, yet infinite Hardy-Krause variation on `[0, 1]^2`.

## Source correspondence

* Lemma 2.17 (`\label{lemma:variationofdifferentiable}`, `versio6.tex`, lines 327–333):
  `HasContMixedPartialsOn.memBVHK`, `hkVariation_eq_sum_integral_abs_mixedPartial`,
  `vitaliVariation_eq_integral_abs_mixedPartial`, `memBVHK_exp_linear`.

## Formalization Notes and formalization notes

* In Lemma 2.17 (`versio6.tex`, lines 327–333, in
  `arXiv:2511.11110`), the printed hypothesis states only that the top-order mixed partial `$f_t$
  exists and is continuous on $[s, t]$`. Continuity of `$f_t$` alone does not imply
  `$f \in BVHK[s, t]$`:
  `oscillatorySnd2D` is continuous on `ℝ^2` with everywhere-existing first partials and
  identically zero second-order mixed partials in both orders (`mixedPartial_univ_oscillatorySnd2D`,
  `hasDerivAt_coordDeriv_zero_oscillatorySnd2D`, `hasDerivAt_coordDeriv_one_oscillatorySnd2D`), yet
  `¬ MemBVHK oscillatorySnd2D 0 1` (`not_memBVHK_snd_oscillatoryPrimitive`). Stating Lemma 2.17
  with `HasContMixedPartialsOn Finset.univ f (hyperrect s t)` supplies the intended lower-order
  mixed partial regularity.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2511_11110

section SmoothVariation

variable {N : ℕ}

/-- Coordinate splice embedding `u : v → ℝ` into `Fin N → ℝ` with anchor `z` outside `v`. -/
def subBoxSplice (v : Finset (Fin N)) (z : Fin N → ℝ) (u : v → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ v then u ⟨i, hi⟩ else z i

/-- Closed coordinate box `∏_{m ∈ v} [s m, t m]` in `v → ℝ`. -/
def subBoxIcc (v : Finset (Fin N)) (s t : Fin N → ℝ) : Set (v → ℝ) :=
  Set.univ.pi fun m : v ↦ Set.Icc (s m.1) (t m.1)

/-- Lebesgue integral `∫_{s_v}^{t_v} g(u_v : z_{-v}) du_v` over `subBoxIcc v s t`. -/
noncomputable def subBoxSetIntegral (v : Finset (Fin N)) (g : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ :=
  ∫ u in subBoxIcc v s t, g (subBoxSplice v z u)

theorem subBoxSplice_def (v : Finset (Fin N)) (z : Fin N → ℝ) (u : v → ℝ) :
    subBoxSplice v z u = fun i ↦ if hi : i ∈ v then u ⟨i, hi⟩ else z i := by rfl
theorem subBoxIcc_def (v : Finset (Fin N)) (s t : Fin N → ℝ) :
    subBoxIcc v s t = Set.univ.pi fun m : v ↦ Set.Icc (s m.1) (t m.1) := by rfl
theorem subBoxSetIntegral_def (v : Finset (Fin N)) (g : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subBoxSetIntegral v g s t z = ∫ u in subBoxIcc v s t, g (subBoxSplice v z u) := by rfl

theorem continuous_subBoxSplice (v : Finset (Fin N)) (z : Fin N → ℝ) :
    Continuous (subBoxSplice v z) := by
  refine continuous_pi fun i ↦ ?_
  dsimp only [subBoxSplice]; split_ifs with hi
  · exact continuous_apply (⟨i, hi⟩ : v)
  · exact continuous_const

theorem isCompact_subBoxIcc (v : Finset (Fin N)) (s t : Fin N → ℝ) :
    IsCompact (subBoxIcc v s t) := isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem subBoxSplice_mem_hyperrect {v : Finset (Fin N)} {s t a b z : Fin N → ℝ}
    (hz : z ∈ hyperrect s t) (hsa : ∀ i ∈ v, s i ≤ a i) (hbt : ∀ i ∈ v, b i ≤ t i)
    {u : v → ℝ} (hu : u ∈ subBoxIcc v a b) : subBoxSplice v z u ∈ hyperrect s t := by
  rw [mem_hyperrect_iff] at hz ⊢; intro i; dsimp only [subBoxSplice]
  split_ifs with hi
  · have hm := Set.mem_univ_pi.mp hu ⟨i, hi⟩
    exact ⟨(hsa i hi).trans hm.1, hm.2.trans (hbt i hi)⟩
  · exact hz i

theorem integrableOn_subBoxIcc {v : Finset (Fin N)} {g : (Fin N → ℝ) → ℝ}
    {s t a b z : Fin N → ℝ} (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hsa : ∀ i ∈ v, s i ≤ a i) (hbt : ∀ i ∈ v, b i ≤ t i) :
    IntegrableOn (fun u ↦ g (subBoxSplice v z u)) (subBoxIcc v a b) := by
  refine (hg.comp (continuous_subBoxSplice v z).continuousOn ?_).integrableOn_compact
    (isCompact_subBoxIcc v a b)
  exact fun _ hu ↦ subBoxSplice_mem_hyperrect hz hsa hbt hu

@[simp, grind =] theorem subBoxSetIntegral_empty (g : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subBoxSetIntegral ∅ g s t z = g z := by
  have huniv : subBoxIcc (∅ : Finset (Fin N)) s t = Set.univ := by ext u; simp [subBoxIcc]
  have hsp : ∀ u : ↥(∅ : Finset (Fin N)) → ℝ, subBoxSplice ∅ z u = z := fun _ ↦ by
    ext i; simp [subBoxSplice]
  have hvol : volume (Set.univ : Set (↥(∅ : Finset (Fin N)) → ℝ)) = 1 := by
    change Measure.pi _ _ = 1; rw [Measure.pi_univ]; simp
  simp [subBoxSetIntegral, huniv, hsp, Measure.real, hvol]

private theorem integrableOn_prod_subBoxSplice (j : Fin N) (w : Finset (Fin N))
    {g : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ} {lj uj : ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hlj : s j ≤ lj) (huj : uj ≤ t j)
    (hsa : ∀ i ∈ w, s i ≤ a i) (hbt : ∀ i ∈ w, b i ≤ t i) :
    IntegrableOn (fun p : ℝ × (w → ℝ) ↦ g (subBoxSplice w (Function.update z j p.1) p.2))
      (Set.Icc lj uj ×ˢ subBoxIcc w a b) := by
  have hcont_sp : Continuous fun p : ℝ × (w → ℝ) ↦ subBoxSplice w (Function.update z j p.1) p.2 :=
    continuous_pi fun i ↦ by
      dsimp only [subBoxSplice]; split_ifs with hiw
      · exact (continuous_apply (⟨i, hiw⟩ : w)).comp continuous_snd
      · by_cases hij : i = j
        · subst hij; simpa using continuous_fst
        · simpa [Function.update, hij] using continuous_const
  refine (hg.comp hcont_sp.continuousOn fun ⟨x, u⟩ hp ↦ ?_).integrableOn_compact
    (isCompact_Icc.prod (isCompact_subBoxIcc w a b))
  obtain ⟨hx, hu⟩ := Set.mem_prod.mp hp
  exact subBoxSplice_mem_hyperrect (update_mem_hyperrect hz j ⟨hlj.trans hx.1, hx.2.trans huj⟩)
    hsa hbt hu

private theorem subBoxSetIntegral_insert {j : Fin N} {w : Finset (Fin N)} (hj : j ∉ w)
    {g : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hsa : ∀ i ∈ insert j w, s i ≤ a i) (hbt : ∀ i ∈ insert j w, b i ≤ t i) :
    subBoxSetIntegral (insert j w) g a b z =
      ∫ x in Set.Icc (a j) (b j), subBoxSetIntegral w g a b (Function.update z j x) := by
  let _ : Unique {m : ↥(insert j w) // m.1 = j} :=
    { default := ⟨⟨j, Finset.mem_insert_self j w⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Subtype.ext hk) }
  let eW : {m : ↥(insert j w) // ¬ m.1 = j} ≃ w :=
    { toFun := fun q ↦ ⟨q.1.1, (Finset.mem_insert.mp q.1.2).resolve_left q.2⟩
      invFun := fun m ↦ ⟨⟨m.1, Finset.mem_insert_of_mem m.2⟩, fun h ↦ hj (h ▸ m.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e1 : ℝ ≃ᵐ ({m : ↥(insert j w) // m.1 = j} → ℝ) :=
    (MeasurableEquiv.funUnique {m : ↥(insert j w) // m.1 = j} ℝ).symm
  let e2 : (w → ℝ) ≃ᵐ ({m : ↥(insert j w) // ¬ m.1 = j} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : w ↦ ℝ) eW).symm
  let eSplit : (({m : ↥(insert j w) // m.1 = j} → ℝ) ×
      ({m : ↥(insert j w) // ¬ m.1 = j} → ℝ)) ≃ᵐ (↥(insert j w) → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert j w) ↦ ℝ) (fun m ↦ m.1 = j)).symm
  let e : (ℝ × (w → ℝ)) ≃ᵐ (↥(insert j w) → ℝ) := (e1.prodCongr e2).trans eSplit
  have hmp12 : MeasurePreserving (e1.prodCongr e2) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    convert (((volume_preserving_funUnique {m : ↥(insert j w) // m.1 = j} ℝ).symm).prod
      ((volume_measurePreserving_piCongrLeft (fun _ : w ↦ ℝ) eW).symm))
    rfl
  have hmp : MeasurePreserving e volume volume :=
    hmp12.trans ((volume_preserving_piEquivPiSubtypeProd (fun _ : ↥(insert j w) ↦ ℝ)
      (fun m ↦ m.1 = j)).symm)
  have he_eval : ∀ (x : ℝ) (u : w → ℝ) (m : ↥(insert j w)),
      e (x, u) m = if hm : m.1 = j then x
        else u ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left hm⟩ := fun _ _ _ ↦ rfl
  have hpre : e ⁻¹' subBoxIcc (insert j w) a b = Set.Icc (a j) (b j) ×ˢ subBoxIcc w a b := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, subBoxIcc, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, he_eval]
    constructor
    · intro h
      refine ⟨by simpa using h ⟨j, Finset.mem_insert_self j w⟩, fun m ↦ ?_⟩
      have hmj : m.1 ≠ j := fun hEq ↦ hj (hEq ▸ m.2)
      simpa [hmj] using h ⟨m.1, Finset.mem_insert_of_mem m.2⟩
    · rintro ⟨hx, hu⟩ ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; simpa using hx
      · simp only [hij, ↓reduceDIte]
        exact hu ⟨i, (Finset.mem_insert.mp hi).resolve_left hij⟩
  have hsp : ∀ (x : ℝ) (u : w → ℝ),
      subBoxSplice (insert j w) z (e (x, u)) = subBoxSplice w (Function.update z j x) u := by
    intro x u; ext i; dsimp only [subBoxSplice]
    by_cases hij : i = j
    · subst hij; simp [he_eval, hj]
    · by_cases hiw : i ∈ w
      · have hins : i ∈ insert j w := Finset.mem_insert_of_mem hiw
        simp [hins, hiw, he_eval, hij]
      · have hnins : i ∉ insert j w := by simp [hij, hiw]
        simp [hnins, hiw, Function.update, hij]
  have hint := integrableOn_prod_subBoxSplice j w hg hz (hsa j (Finset.mem_insert_self j w))
    (hbt j (Finset.mem_insert_self j w)) (fun i hi ↦ hsa i (Finset.mem_insert_of_mem hi))
    (fun i hi ↦ hbt i (Finset.mem_insert_of_mem hi))
  rw [subBoxSetIntegral, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  have hfun : (fun p : ℝ × (w → ℝ) ↦ g (subBoxSplice (insert j w) z (e p))) =
      fun p ↦ g (subBoxSplice w (Function.update z j p.1) p.2) :=
    funext fun ⟨x, u⟩ ↦ congrArg g (hsp x u)
  rw [hfun, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint
  exact setIntegral_prod _ hint

private theorem subBoxSetIntegral_insert_swap {j : Fin N} {w : Finset (Fin N)} (hj : j ∉ w)
    {g : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ}
    (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hsa : ∀ i ∈ insert j w, s i ≤ a i) (hbt : ∀ i ∈ insert j w, b i ≤ t i) :
    subBoxSetIntegral (insert j w) g a b z =
      ∫ u in subBoxIcc w a b, ∫ x in Set.Icc (a j) (b j),
        g (subBoxSplice w (Function.update z j x) u) := by
  rw [subBoxSetIntegral_insert hj hg hz hsa hbt]
  have hint := integrableOn_prod_subBoxSplice j w hg hz (hsa j (Finset.mem_insert_self j w))
    (hbt j (Finset.mem_insert_self j w)) (fun i hi ↦ hsa i (Finset.mem_insert_of_mem hi))
    (fun i hi ↦ hbt i (Finset.mem_insert_of_mem hi))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  exact integral_integral_swap hint

private theorem sum_setIntegral_Icc_partition1D {a b : ℝ} (P : Partition1D a b) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Icc a b)) :
    (∑ k : Fin P.n, ∫ x in Set.Icc (P.lower k) (P.upper k), φ x) = ∫ x in Set.Icc a b, φ x := by
  have hseq : ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ) (hmono : Monotone pts)
      (hmem : ∀ i, pts i ∈ Set.Icc a b),
      (∑ k : Fin m, ∫ x in Set.Icc (pts k.castSucc) (pts k.succ), φ x) =
        ∫ x in Set.Icc (pts 0) (pts (Fin.last m)), φ x := by
    intro m; induction m with
    | zero =>
        intro pts _ _
        simp [Fin.last, integral_Icc_eq_integral_Ioc]
    | succ m ih =>
        intro pts hmono hmem
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (fun i ↦ pts i.castSucc)
          (fun _ _ hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)) (fun i ↦ hmem i.castSucc)
        simp only [Fin.castSucc_zero] at hprev
        have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [hcs, hprev, hlast]
        have hle1 : pts 0 ≤ pts (Fin.last m).castSucc := hmono (Fin.zero_le _)
        have hle2 : pts (Fin.last m).castSucc ≤ pts (Fin.last (m + 1)) :=
          hlast ▸ hmono (Fin.castSucc_le_succ _)
        have hi1 : IntervalIntegrable φ volume (pts 0) (pts (Fin.last m).castSucc) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr
            (hφ.mono_set (Set.Icc_subset_Icc (hmem 0).1 (hmem _).2))
        have hi2 : IntervalIntegrable φ volume
            (pts (Fin.last m).castSucc) (pts (Fin.last (m + 1))) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle2).mpr
            (hφ.mono_set (Set.Icc_subset_Icc (hmem _).1 (hmem _).2))
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle1,
          ← intervalIntegral.integral_of_le hle2,
          ← intervalIntegral.integral_of_le (hle1.trans hle2)]
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  simpa only [Partition1D.lower_apply, Partition1D.upper_apply, P.first_eq, P.last_eq] using
    hseq P.n P.pts P.mono P.pts_mem_Icc

theorem subBoxSetIntegral_congr {v : Finset (Fin N)} (g : (Fin N → ℝ) → ℝ)
    {s₁ t₁ z₁ s₂ t₂ z₂ : Fin N → ℝ} (hs : ∀ i ∈ v, s₁ i = s₂ i) (ht : ∀ i ∈ v, t₁ i = t₂ i)
    (hz : ∀ i ∉ v, z₁ i = z₂ i) :
    subBoxSetIntegral v g s₁ t₁ z₁ = subBoxSetIntegral v g s₂ t₂ z₂ := by
  have hset : subBoxIcc v s₁ t₁ = subBoxIcc v s₂ t₂ := by
    ext u; simp only [subBoxIcc, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun m ↦ by rw [hs m.1 m.2, ht m.1 m.2]
  have hsp : ∀ u : v → ℝ, subBoxSplice v z₁ u = subBoxSplice v z₂ u := fun u ↦ by
    ext i; dsimp only [subBoxSplice]; split_ifs with hi
    · rfl
    · exact hz i hi
  simp only [subBoxSetIntegral, hset, hsp]

/-- Exact finite-cell additivity of `subBoxSetIntegral v g` across any `SubGridPartition v s t`. -/
theorem sum_subBoxSetIntegral_cells (v : Finset (Fin N)) {g : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} (hg : ContinuousOn g (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (P : SubGridPartition v s t) :
    (∑ c : P.Idx, subBoxSetIntegral v g (P.cellLower c z) (P.cellUpper c z) z) =
      subBoxSetIntegral v g s t z := by
  induction v using Finset.induction_on generalizing z with
  | empty =>
      let _ : Unique P.Idx :=
        { default := fun m ↦ (Finset.notMem_empty m.1 m.2).elim
          uniq := fun _ ↦ funext fun m ↦ (Finset.notMem_empty m.1 m.2).elim }
      rw [Fintype.sum_unique]; simp
  | insert j w hj ih =>
      let jMem : ↥(insert j w) := ⟨j, Finset.mem_insert_self j w⟩
      let Pw : SubGridPartition w s t := fun m ↦ P ⟨m.1, Finset.mem_insert_of_mem m.2⟩
      let e : P.Idx ≃ Fin (P jMem).n × Pw.Idx :=
        { toFun := fun c ↦ (c jMem, fun m ↦ c ⟨m.1, Finset.mem_insert_of_mem m.2⟩)
          invFun := fun p m ↦
            if hmj : m.1 = j then
              Fin.cast (congrArg (fun x ↦ (P x).n) (Subtype.ext hmj.symm)) p.1
            else p.2 ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left hmj⟩
          left_inv := fun c ↦ by
            ext m; by_cases hmj : m.1 = j
            · have hm : m = jMem := Subtype.ext hmj; subst hm; simp
            · simp [hmj]
          right_inv := fun ⟨k, c'⟩ ↦
            Prod.ext (by simp [jMem]) (funext fun m ↦ by
              have hne : m.1 ≠ j := fun h ↦ hj (h ▸ m.2); simp [hne]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcell : ∀ (k : Fin (P jMem).n) (c' : Pw.Idx),
          subBoxSetIntegral (insert j w) g
              (P.cellLower (e.symm (k, c')) z) (P.cellUpper (e.symm (k, c')) z) z =
            ∫ x in Set.Icc ((P jMem).lower k) ((P jMem).upper k),
              subBoxSetIntegral w g (Pw.cellLower c' (Function.update z j x))
                (Pw.cellUpper c' (Function.update z j x)) (Function.update z j x) := by
        intro k c'
        let c := e.symm (k, c')
        have hsa_c : ∀ i ∈ insert j w, s i ≤ P.cellLower c z i := fun i hi ↦ by
          rw [P.cellLower_of_mem c z hi]; exact ((P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)).1
        have hbt_c : ∀ i ∈ insert j w, P.cellUpper c z i ≤ t i := fun i hi ↦ by
          rw [P.cellUpper_of_mem c z hi]; exact ((P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)).2
        rw [subBoxSetIntegral_insert hj hg hz hsa_c hbt_c]
        have hjL : P.cellLower c z j = (P jMem).lower k := by
          rw [P.cellLower_of_mem c z (Finset.mem_insert_self j w)]
          simp [c, e, jMem]
        have hjU : P.cellUpper c z j = (P jMem).upper k := by
          rw [P.cellUpper_of_mem c z (Finset.mem_insert_self j w)]
          simp [c, e, jMem]
        rw [hjL, hjU]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        exact subBoxSetIntegral_congr g
          (fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            rw [P.cellLower_of_mem c z (Finset.mem_insert_of_mem hi), Pw.cellLower_of_mem _ _ hi]
            simp [Pw, c, e, hij])
          (fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            rw [P.cellUpper_of_mem c z (Finset.mem_insert_of_mem hi), Pw.cellUpper_of_mem _ _ hi]
            simp [Pw, c, e, hij])
          (fun _ _ ↦ rfl)
      simp_rw [hcell]; rw [Finset.sum_comm]
      have hint_cell : ∀ c' : Pw.Idx, IntegrableOn
          (fun x ↦ subBoxSetIntegral w g (Pw.cellLower c' (Function.update z j x))
            (Pw.cellUpper c' (Function.update z j x)) (Function.update z j x))
          (Set.Icc (s j) (t j)) := by
        intro c'
        have hint_p := integrableOn_prod_subBoxSplice j w
          (a := Pw.cellLower c' z) (b := Pw.cellUpper c' z) hg hz le_rfl le_rfl
          (fun i hi ↦ by rw [Pw.cellLower_of_mem c' z hi]; exact ((Pw ⟨i, hi⟩).lower_mem_Icc _).1)
          (fun i hi ↦ by rw [Pw.cellUpper_of_mem c' z hi]; exact ((Pw ⟨i, hi⟩).upper_mem_Icc _).2)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_p
        have hleft := hint_p.integral_prod_left
        have hcongr : (fun x ↦ subBoxSetIntegral w g (Pw.cellLower c' (Function.update z j x))
            (Pw.cellUpper c' (Function.update z j x)) (Function.update z j x)) =
            fun x ↦ ∫ u in subBoxIcc w (Pw.cellLower c' z) (Pw.cellUpper c' z),
              g (subBoxSplice w (Function.update z j x) u) := funext fun x ↦
          subBoxSetIntegral_congr g
            (fun i hi ↦ by rw [Pw.cellLower_of_mem c' _ hi, Pw.cellLower_of_mem c' z hi])
            (fun i hi ↦ by rw [Pw.cellUpper_of_mem c' _ hi, Pw.cellUpper_of_mem c' z hi])
            (fun _ _ ↦ rfl)
        rwa [IntegrableOn, hcongr]
      simp_rw [fun c' ↦ sum_setIntegral_Icc_partition1D (P jMem) (hint_cell c')]
      rw [← integral_finsetSum _ fun c' _ ↦ hint_cell c',
        subBoxSetIntegral_insert hj hg hz (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)]
      exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
        ih (update_mem_hyperrect hz j hx) Pw

/-- Iterated multivariate fundamental theorem of calculus for `subRectIncrement` under
`HasContMixedPartialsOn`. -/
theorem subRectIncrement_eq_subBoxSetIntegral_mixedPartial (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} {s t a b z : Fin N → ℝ}
    (hf : HasContMixedPartialsOn v f (hyperrect s t)) (hz : z ∈ hyperrect s t)
    (hsa : ∀ i ∈ v, s i ≤ a i) (hab : ∀ i ∈ v, a i ≤ b i) (hbt : ∀ i ∈ v, b i ≤ t i) :
    subRectIncrement v f a b z = subBoxSetIntegral v (mixedPartial v f) a b z := by
  induction v using Finset.induction_on generalizing z with
  | empty => simp
  | insert j w hj ih =>
      have hw_f : HasContMixedPartialsOn w f (hyperrect s t) :=
        hf.mono_finset (Finset.subset_insert j w)
      have hsa_w : ∀ i ∈ w, s i ≤ a i := fun i hi ↦ hsa i (Finset.mem_insert_of_mem hi)
      have hab_w : ∀ i ∈ w, a i ≤ b i := fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)
      have hbt_w : ∀ i ∈ w, b i ≤ t i := fun i hi ↦ hbt i (Finset.mem_insert_of_mem hi)
      have hj_mem : j ∈ insert j w := Finset.mem_insert_self j w
      have hzb : Function.update z j (b j) ∈ hyperrect s t :=
        update_mem_hyperrect hz j ⟨(hsa j hj_mem).trans (hab j hj_mem), hbt j hj_mem⟩
      have hza : Function.update z j (a j) ∈ hyperrect s t :=
        update_mem_hyperrect hz j ⟨hsa j hj_mem, (hab j hj_mem).trans (hbt j hj_mem)⟩
      rw [subRectIncrement_insert hj, coordDiff_apply, ih hw_f hzb hsa_w hab_w hbt_w,
        ih hw_f hza hsa_w hab_w hbt_w, subBoxSetIntegral, subBoxSetIntegral,
        ← integral_sub (integrableOn_subBoxIcc (hw_f.continuousOn_mixedPartial Subset.rfl)
          hzb hsa_w hbt_w)
          (integrableOn_subBoxIcc (hw_f.continuousOn_mixedPartial Subset.rfl) hza hsa_w hbt_w),
        subBoxSetIntegral_insert_swap hj (hf.continuousOn_mixedPartial Subset.rfl) hz hsa hbt]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun u hu ↦ ?_
      let x₀ := subBoxSplice w z u
      have hx₀ : x₀ ∈ hyperrect s t := subBoxSplice_mem_hyperrect hz hsa_w hbt_w hu
      have hsp_upd : ∀ c : ℝ,
          subBoxSplice w (Function.update z j c) u = Function.update x₀ j c := fun c ↦ by
        ext i; dsimp only [x₀]
        by_cases hij : i = j
        · subst hij; simp [subBoxSplice, hj]
        · by_cases hiw : i ∈ w <;> simp [Function.update, subBoxSplice, hij, hiw]
      simp_rw [hsp_upd]
      have hle_j : a j ≤ b j := hab j hj_mem
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_j]
      have hmem_c : ∀ c ∈ Set.uIcc (a j) (b j), Function.update x₀ j c ∈ hyperrect s t := by
        intro c hc; rw [Set.uIcc_of_le hle_j] at hc
        exact update_mem_hyperrect hx₀ j ⟨(hsa j hj_mem).trans hc.1, hc.2.trans (hbt j hj_mem)⟩
      have hderiv : ∀ c ∈ Set.uIcc (a j) (b j),
          HasDerivAt (fun y ↦ mixedPartial w f (Function.update x₀ j y))
            (mixedPartial (insert j w) f (Function.update x₀ j c)) c := by
        intro c hc
        simpa [Function.update_self] using
          hf.hasDerivAt_mixedPartial (Finset.subset_insert j w) hj_mem hj (hmem_c c hc)
      have hcont : ContinuousOn (fun c ↦ mixedPartial (insert j w) f (Function.update x₀ j c))
          (Set.uIcc (a j) (b j)) :=
        (hf.continuousOn_mixedPartial Subset.rfl).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ x₀).update j continuous_id).continuousOn
          hmem_c
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

/-- Integral identity for `eSubVitaliVariation` of a function with continuous mixed partials on
`[s, t]`. -/
theorem eSubVitaliVariation_eq_ofReal_subBoxSetIntegral_abs_mixedPartial {v : Finset (Fin N)}
    (hv : v.Nonempty) {f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : HasContMixedPartialsOn v f (hyperrect s t)) (hz : z ∈ hyperrect s t) :
    eSubVitaliVariation v f s t z =
      ENNReal.ofReal (subBoxSetIntegral v (fun x ↦ |mixedPartial v f x|) s t z) := by
  have hst : ∀ i, s i ≤ t i := fun i ↦
    (mem_hyperrect_iff.mp hz i).1.trans (mem_hyperrect_iff.mp hz i).2
  let g := mixedPartial v f
  have hg : ContinuousOn g (hyperrect s t) := hf.continuousOn_mixedPartial Subset.rfl
  have hg_abs : ContinuousOn (fun x ↦ |g x|) (hyperrect s t) := continuous_abs.comp_continuousOn hg
  refine le_antisymm ?_ ?_
  · rw [eSubVitaliVariation_of_nonempty hv]; refine iSup_le fun P ↦ ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [subPartitionVariation_of_nonempty hv, ← sum_subBoxSetIntegral_cells v hg_abs hz P]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hsa_c : ∀ i ∈ v, s i ≤ P.cellLower c z i := fun i hi ↦ by
      rw [P.cellLower_of_mem c z hi]; exact ((P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)).1
    have hab_c : ∀ i ∈ v, P.cellLower c z i ≤ P.cellUpper c z i := fun i _ ↦
      P.cellLower_le_cellUpper c z i
    have hbt_c : ∀ i ∈ v, P.cellUpper c z i ≤ t i := fun i hi ↦ by
      rw [P.cellUpper_of_mem c z hi]; exact ((P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)).2
    rw [subRectIncrement_eq_subBoxSetIntegral_mixedPartial v hf hz hsa_c hab_c hbt_c,
      subBoxSetIntegral, subBoxSetIntegral, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun u ↦ g (subBoxSplice v z u))
  · by_cases htop : eSubVitaliVariation v f s t z = ⊤
    · rw [htop]; exact le_top
    rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    let W : ℝ := volume.real (subBoxIcc v s t) + 1
    have hW_pos : 0 < W := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    let η : ℝ := ε / (2 * W)
    have hη_pos : 0 < η := div_pos hε (mul_pos zero_lt_two hW_pos)
    have huc : UniformContinuousOn g (hyperrect s t) :=
      (isCompact_hyperrect s t).uniformContinuousOn_of_continuous hg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    obtain ⟨P₀, _, hP₀_mesh⟩ := GridPartition.exists_strict_mesh_lt hst hδ_pos
    let P : SubGridPartition v s t := P₀.restrict v
    have hcell_est : ∀ c : P.Idx,
        subBoxSetIntegral v (fun x ↦ |g x|) (P.cellLower c z) (P.cellUpper c z) z ≤
          |subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z| + (2 * η) *
            subBoxSetIntegral v (fun _ ↦ (1 : ℝ)) (P.cellLower c z) (P.cellUpper c z) z := by
      intro c
      let Jc := subBoxIcc v (P.cellLower c z) (P.cellUpper c z)
      let u₀ : v → ℝ := fun m ↦ (P m).lower (c m)
      let x₀ := subBoxSplice v z u₀
      have hu₀_mem : u₀ ∈ Jc := Set.mem_univ_pi.mpr fun m ↦ by
        rw [P.cellLower_of_mem c z m.2, P.cellUpper_of_mem c z m.2]
        exact ⟨le_rfl, (P m).lower_le_upper (c m)⟩
      have hsa_c : ∀ i ∈ v, s i ≤ P.cellLower c z i := fun i hi ↦ by
        rw [P.cellLower_of_mem c z hi]; exact ((P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)).1
      have hab_c : ∀ i ∈ v, P.cellLower c z i ≤ P.cellUpper c z i := fun i _ ↦
        P.cellLower_le_cellUpper c z i
      have hbt_c : ∀ i ∈ v, P.cellUpper c z i ≤ t i := fun i hi ↦ by
        rw [P.cellUpper_of_mem c z hi]; exact ((P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)).2
      have hx₀_mem : x₀ ∈ hyperrect s t := subBoxSplice_mem_hyperrect hz hsa_c hbt_c hu₀_mem
      have hdiff_le : ∀ u ∈ Jc, |g (subBoxSplice v z u) - g x₀| ≤ η := by
        intro u hu
        have hu_mem : subBoxSplice v z u ∈ hyperrect s t :=
          subBoxSplice_mem_hyperrect hz hsa_c hbt_c hu
        have hdist : dist (subBoxSplice v z u) x₀ < δ := by
          refine lt_of_le_of_lt ?_ hP₀_mesh
          rw [dist_pi_le_iff P₀.mesh_nonneg]; intro i
          dsimp only [subBoxSplice, x₀, u₀]
          split_ifs with hi
          · have hI := Set.mem_univ_pi.mp hu ⟨i, hi⟩
            rw [P.cellLower_of_mem c z hi, P.cellUpper_of_mem c z hi] at hI
            dsimp only [P] at hI ⊢
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hI.1)]
            exact (sub_le_sub_right hI.2 _).trans
              (((le_abs_self _).trans ((P₀ i).abs_sub_le_mesh _)).trans (P₀.coord_mesh_le i))
          · simp [P₀.mesh_nonneg]
        exact (Real.dist_eq _ _ ▸ hδ _ hu_mem _ hx₀_mem hdist).le
      have hint_g : IntegrableOn (fun u ↦ g (subBoxSplice v z u)) Jc :=
        integrableOn_subBoxIcc hg hz hsa_c hbt_c
      have hint_abs : IntegrableOn (fun u ↦ |g (subBoxSplice v z u)|) Jc :=
        integrableOn_subBoxIcc hg_abs hz hsa_c hbt_c
      have hint_const : ∀ r : ℝ, IntegrableOn (fun _ : v → ℝ ↦ r) Jc := fun r ↦
        continuousOn_const.integrableOn_compact (isCompact_subBoxIcc v _ _)
      have hmeasJc : MeasurableSet Jc := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have h1 : (∫ u in Jc, |g (subBoxSplice v z u)|) ≤
          (∫ _ in Jc, (|g x₀| + η)) := by
        refine setIntegral_mono_on hint_abs (hint_const _) hmeasJc fun u hu ↦ ?_
        have htri : |g (subBoxSplice v z u)| - |g x₀| ≤ |g (subBoxSplice v z u) - g x₀| :=
          abs_sub_abs_le_abs_sub _ _
        linarith [hdiff_le u hu]
      have h2 : volume.real Jc * |g x₀| ≤
          |∫ u in Jc, g (subBoxSplice v z u)| + volume.real Jc * η := by
        have hconst_int : (∫ _ in Jc, g x₀) = volume.real Jc * g x₀ := by simp [smul_eq_mul]
        have hsub_int : (∫ u in Jc, (g x₀ - g (subBoxSplice v z u))) =
            (∫ _ in Jc, g x₀) - ∫ u in Jc, g (subBoxSplice v z u) :=
          integral_sub (hint_const (g x₀)) hint_g
        have hnorm_sub : |∫ u in Jc, (g x₀ - g (subBoxSplice v z u))| ≤ volume.real Jc * η := by
          calc
            |∫ u in Jc, (g x₀ - g (subBoxSplice v z u))| ≤
                ∫ u in Jc, |g x₀ - g (subBoxSplice v z u)| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun u ↦ g x₀ - g (subBoxSplice v z u))
            _ ≤ ∫ _ in Jc, η := by
              refine setIntegral_mono_on ((hint_const (g x₀)).sub hint_g).norm (hint_const η)
                hmeasJc fun u hu ↦ ?_
              simpa [Real.norm_eq_abs, abs_sub_comm] using hdiff_le u hu
            _ = volume.real Jc * η := by simp [smul_eq_mul]
        have habs_mul : |volume.real Jc * g x₀| = volume.real Jc * |g x₀| := by
          rw [abs_mul, Measure.real_def, abs_of_nonneg ENNReal.toReal_nonneg]
        have hid : volume.real Jc * g x₀ =
            (∫ u in Jc, g (subBoxSplice v z u)) + ∫ u in Jc, (g x₀ - g (subBoxSplice v z u)) := by
          linarith
        have htri := abs_add_le
          (∫ u in Jc, g (subBoxSplice v z u)) (∫ u in Jc, (g x₀ - g (subBoxSplice v z u)))
        rw [← hid, habs_mul] at htri
        linarith
      have hconst_add : (∫ _ in Jc, (|g x₀| + η)) = volume.real Jc * (|g x₀| + η) := by
        simp [smul_eq_mul]
      have hone : subBoxSetIntegral v (fun _ ↦ (1 : ℝ)) (P.cellLower c z) (P.cellUpper c z) z =
          volume.real Jc := by simp [subBoxSetIntegral, Jc]
      rw [subRectIncrement_eq_subBoxSetIntegral_mixedPartial v hf hz hsa_c hab_c hbt_c, hone]
      change (∫ u in Jc, |g (subBoxSplice v z u)|) ≤ |∫ u in Jc, g (subBoxSplice v z u)| + _
      linarith [h1, h2, hconst_add]
    calc
      subBoxSetIntegral v (fun x ↦ |g x|) s t z =
          ∑ c : P.Idx, subBoxSetIntegral v (fun x ↦ |g x|)
            (P.cellLower c z) (P.cellUpper c z) z :=
        (sum_subBoxSetIntegral_cells v hg_abs hz P).symm
      _ ≤ ∑ c : P.Idx, (|subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z| +
            (2 * η) * subBoxSetIntegral v (fun _ ↦ (1 : ℝ))
              (P.cellLower c z) (P.cellUpper c z) z) :=
        Finset.sum_le_sum fun c _ ↦ hcell_est c
      _ = subPartitionVariation P f z +
            (2 * η) * subBoxSetIntegral v (fun _ ↦ (1 : ℝ)) s t z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_subBoxSetIntegral_cells v continuousOn_const hz P,
          subPartitionVariation_of_nonempty hv]
      _ ≤ (eSubVitaliVariation v f s t z).toReal + ε := by
        have hvar_le : subPartitionVariation P f z ≤ (eSubVitaliVariation v f s t z).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal htop).mp (ofReal_subPartitionVariation_le P f z)
        have hone_tot : subBoxSetIntegral v (fun _ ↦ (1 : ℝ)) s t z =
            volume.real (subBoxIcc v s t) := by simp [subBoxSetIntegral]
        have hvol_lt : volume.real (subBoxIcc v s t) ≤ W := le_add_of_nonneg_right zero_le_one
        have h2ηW : (2 * η) * W = ε := by
          dsimp [η]; field_simp [hW_pos.ne']
        have herr : (2 * η) * subBoxSetIntegral v (fun _ ↦ (1 : ℝ)) s t z ≤ ε := by
          rw [hone_tot, ← h2ηW]
          exact mul_le_mul_of_nonneg_left hvol_lt (by positivity)
        linarith

/-- Any function with continuous mixed partials of all orders on `hyperrect s t` (`s ≤ t`) has
bounded Hardy-Krause variation on `[s, t]`. -/
theorem HasContMixedPartialsOn.memBVHK {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ i, s i ≤ t i) (hf : HasContMixedPartialsOn Finset.univ f (hyperrect s t)) :
    MemBVHK f s t := by
  refine memBVHK_iff.mpr fun v hv ↦ ?_
  rw [memSubBV_iff, eSubVitaliVariation_eq_ofReal_subBoxSetIntegral_abs_mixedPartial hv
    (hf.mono_finset (Finset.subset_univ v)) (right_mem_hyperrect hst)]
  exact ENNReal.ofReal_lt_top

/-- Integral formula for `subVitaliVariation` under `HasContMixedPartialsOn`. -/
theorem subVitaliVariation_eq_subBoxSetIntegral_abs_mixedPartial {v : Finset (Fin N)}
    (hv : v.Nonempty) {f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : HasContMixedPartialsOn v f (hyperrect s t)) (hz : z ∈ hyperrect s t) :
    subVitaliVariation v f s t z =
      subBoxSetIntegral v (fun x ↦ |mixedPartial v f x|) s t z := by
  rw [subVitaliVariation_def,
    eSubVitaliVariation_eq_ofReal_subBoxSetIntegral_abs_mixedPartial hv hf hz,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ abs_nonneg _

/-- Integral formula for the Hardy-Krause variation `hkVariation f s t` under continuous mixed
partial differentiability of all orders on `hyperrect s t`. -/
theorem hkVariation_eq_sum_integral_abs_mixedPartial {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ i, s i ≤ t i) (hf : HasContMixedPartialsOn Finset.univ f (hyperrect s t)) :
    hkVariation f s t =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        subBoxSetIntegral v (fun x ↦ |mixedPartial v f x|) s t t := by
  rw [(hf.memBVHK hst).hkVariation_eq_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
  exact subVitaliVariation_eq_subBoxSetIntegral_abs_mixedPartial hv_ne
    (hf.mono_finset (Finset.subset_univ v)) (right_mem_hyperrect hst)

theorem subBoxSetIntegral_univ_eq_integral_hyperrect (g : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subBoxSetIntegral Finset.univ g s t z = ∫ x in hyperrect s t, g x := by
  let eUniv : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : (Fin N → ℝ) ≃ᵐ (↥(Finset.univ : Finset (Fin N)) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) eUniv).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) eUniv).symm
  have hpre : e ⁻¹' subBoxIcc Finset.univ s t = hyperrect s t := by
    ext x
    simp only [Set.mem_preimage, mem_hyperrect_iff, subBoxIcc, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h m ↦ h m.1⟩
  have hsp : ∀ x : Fin N → ℝ, subBoxSplice Finset.univ z (e x) = x := fun x ↦ by
    ext i; simp only [subBoxSplice, Finset.mem_univ, ↓reduceDIte]; rfl
  rw [subBoxSetIntegral, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  simp_rw [hsp]

/-- Full-dimensional Vitali variation integral formula `V(f, [s, t]) = ∫_{[s, t]} |f_t(x)| dx`
when `0 < N` and `HasContMixedPartialsOn Finset.univ f (hyperrect s t)`. -/
theorem vitaliVariation_eq_integral_abs_mixedPartial (hN : 0 < N) {f : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hst : ∀ i, s i ≤ t i)
    (hf : HasContMixedPartialsOn Finset.univ f (hyperrect s t)) :
    vitaliVariation f s t = ∫ x in hyperrect s t, |mixedPartial Finset.univ f x| := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [vitaliVariation_eq_subVitaliVariation_univ,
    subVitaliVariation_eq_subBoxSetIntegral_abs_mixedPartial huniv hf (right_mem_hyperrect hst),
    subBoxSetIntegral_univ_eq_integral_hyperrect]

/-- Exponential linear functions `x ↦ exp (∑ i, α i * x i)` belong to `BVHK[s, t]` on every
hyperrectangle `s ≤ t` in every dimension `N`. -/
theorem memBVHK_exp_linear (α : Fin N → ℝ) {s t : Fin N → ℝ} (hst : ∀ i, s i ≤ t i) :
    MemBVHK (fun x ↦ Real.exp (∑ i, α i * x i)) s t :=
  (hasContMixedPartialsOn_exp_linear Finset.univ α (hyperrect s t)).memBVHK hst

/-- Bivariate oscillatory witness `(x_0, x_1) ↦ x_1^2 sin(x_1^{-2})` (`0` at `x_1 = 0`) whose
second-order mixed partial derivatives exist and vanish everywhere in both orders, yet whose
Hardy-Krause variation on `[0, 1]^2` is infinite. -/
noncomputable def oscillatorySnd2D (x : Fin 2 → ℝ) : ℝ :=
  TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 1)

@[simp, grind =] theorem oscillatorySnd2D_apply (x : Fin 2 → ℝ) :
    oscillatorySnd2D x = TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 1) := by rfl

theorem continuous_oscillatorySnd2D : Continuous oscillatorySnd2D := by
  have hc : Continuous TauCeti.BoxIntegral.Examples.oscillatoryPrimitive :=
    continuous_iff_continuousAt.mpr fun r ↦
      (TauCeti.BoxIntegral.Examples.hasDerivAt_oscillatoryPrimitive r).continuousAt
  exact hc.comp (continuous_apply 1)

theorem hasDerivAt_oscillatorySnd2D_zero (x : Fin 2 → ℝ) :
    HasDerivAt (fun c : ℝ ↦ oscillatorySnd2D (Function.update x 0 c)) 0 (x 0) := by
  have hconst : (fun c : ℝ ↦ oscillatorySnd2D (Function.update x 0 c)) =
      fun _ ↦ oscillatorySnd2D x := by ext c; simp
  rw [hconst]; exact hasDerivAt_const (x 0) _

theorem hasDerivAt_oscillatorySnd2D_one (x : Fin 2 → ℝ) :
    HasDerivAt (fun c : ℝ ↦ oscillatorySnd2D (Function.update x 1 c))
      (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 1)) (x 1) := by
  have hfun : (fun c : ℝ ↦ oscillatorySnd2D (Function.update x 1 c)) =
      TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c; simp
  rw [hfun]
  exact
    (TauCeti.BoxIntegral.Examples.hasDerivAt_oscillatoryPrimitive (x 1)).differentiableAt.hasDerivAt

theorem hasDerivAt_coordDeriv_zero_oscillatorySnd2D (x : Fin 2 → ℝ) :
    HasDerivAt (fun c : ℝ ↦ coordDeriv 0 oscillatorySnd2D (Function.update x 1 c)) 0 (x 1) := by
  have hzero : coordDeriv 0 oscillatorySnd2D = fun _ ↦ 0 :=
    funext fun y ↦ by rw [coordDeriv_apply]; exact (hasDerivAt_oscillatorySnd2D_zero y).deriv
  rw [hzero]; exact hasDerivAt_const (x 1) 0

theorem hasDerivAt_coordDeriv_one_oscillatorySnd2D (x : Fin 2 → ℝ) :
    HasDerivAt (fun c : ℝ ↦ coordDeriv 1 oscillatorySnd2D (Function.update x 0 c)) 0 (x 0) := by
  have h1 : ∀ y : Fin 2 → ℝ, coordDeriv 1 oscillatorySnd2D y =
      deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (y 1) :=
    fun y ↦ by rw [coordDeriv_apply]; exact (hasDerivAt_oscillatorySnd2D_one y).deriv
  have hconst : (fun c : ℝ ↦ coordDeriv 1 oscillatorySnd2D (Function.update x 0 c)) =
      fun _ ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 1) := by
    ext c; simp [h1]
  rw [hconst]; exact hasDerivAt_const (x 0) _

@[simp] theorem mixedPartial_univ_oscillatorySnd2D :
    mixedPartial (Finset.univ : Finset (Fin 2)) oscillatorySnd2D = fun _ ↦ 0 := by
  have hins : (Finset.univ : Finset (Fin 2)) = insert (1 : Fin 2) {0} := by decide
  have hgt : ∀ j ∈ ({0} : Finset (Fin 2)), j < (1 : Fin 2) := by decide
  rw [hins, mixedPartial_insert_of_gt hgt, mixedPartial_singleton]
  exact funext fun x ↦ by
    rw [coordDeriv_apply]; exact (hasDerivAt_coordDeriv_zero_oscillatorySnd2D x).deriv

/-- Sharpness counterexample for continuous top-order mixed partial alone: `oscillatorySnd2D` is
continuous on `ℝ^2` with everywhere-existing first partials and identically zero second-order
mixed partials in both orders, yet `¬ MemBVHK oscillatorySnd2D 0 1`. -/
theorem not_memBVHK_snd_oscillatoryPrimitive : ¬ MemBVHK oscillatorySnd2D 0 1 := by
  intro hBVHK
  have hsub : MemSubBV ({1} : Finset (Fin 2)) oscillatorySnd2D 0 1 1 :=
    memBVHK_iff.mp hBVHK {1} (Finset.singleton_nonempty 1)
  rw [memSubBV_iff, eSubVitaliVariation_singleton_eq_eVariationOn 1 oscillatorySnd2D 0 1 1
    (by simp : (0 : Fin 2 → ℝ) 1 ≤ (1 : Fin 2 → ℝ) 1)] at hsub
  have hfun : (fun c : ℝ ↦ oscillatorySnd2D (Function.update (1 : Fin 2 → ℝ) 1 c)) =
      TauCeti.BoxIntegral.Examples.oscillatoryPrimitive := by ext c; simp
  have hIcc : Set.Icc ((0 : Fin 2 → ℝ) 1) ((1 : Fin 2 → ℝ) 1) = Set.Icc (0 : ℝ) 1 := rfl
  rw [hfun, hIcc] at hsub
  exact TauCeti.BoxIntegral.Examples.not_boundedVariationOn_oscillatoryPrimitive hsub.ne

end SmoothVariation

end Papers.arxiv_2511_11110

end
