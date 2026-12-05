module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2502_17471.DiscreteMeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-!
# Discrete Liouville Theorems: Solutions to Problems 1 and 2

This module formalizes Sections 5 and 6 (together with the higher-dimensional lattice
generalization from Section 1) of Vilmos Totik's paper *The mean value property (corrected
version)* (`arXiv:2502.17471v1`), establishing:
- Totik's extremal difference proof of Problem 1: any bounded function on `ℤ × ℤ` satisfying the
  discrete mean value property is constant (`problem1_bounded_discrete_harmonic_const` and
  `bdd_discrete_harmonic_const`);
- Totik's extremal ratio proof of Problem 2: any nonnegative function on `ℤ × ℤ` satisfying the
  discrete mean value property is constant (`problem2_nonneg_discrete_harmonic_const`), via the
  Harnack growth bound `0 < f(i, j) ≤ 4^(|i| + |j|)`, diagonal subsequence selection,
  separation of variables `f(i, j) = γ_j β^i`, and constancy of positive concave sequences on `ℤ`
  (`const_of_pos_concave_int`);
- the `d`-dimensional lattice Liouville theorem on `Fin d → ℤ` for `1 ≤ d`
  (`nonneg_lattice_harmonic_const`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17471

/-! ### Shared Pointwise Convergence Helper -/

private theorem hasDiscreteMeanValue_of_tendsto {u : ℕ → ℤ × ℤ → ℝ} {f : ℤ × ℤ → ℝ}
    (hu : ∀ n : ℕ, HasDiscreteMeanValue (u n))
    (hlim : ∀ p : ℤ × ℤ, Filter.Tendsto (fun n ↦ u n p) Filter.atTop (nhds (f p))) :
    HasDiscreteMeanValue f := by
  rw [hasDiscreteMeanValue_def]
  intro p
  rw [hasDiscreteMeanValueAt_def]
  have hrhs : Filter.Tendsto
      (fun n ↦ (1 / 4 : ℝ) *
        (u n (p.1 - 1, p.2) + u n (p.1 + 1, p.2) + u n (p.1, p.2 - 1) + u n (p.1, p.2 + 1)))
      Filter.atTop
      (nhds ((1 / 4 : ℝ) *
        (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1)))) :=
    ((((hlim (p.1 - 1, p.2)).add (hlim (p.1 + 1, p.2))).add
      (hlim (p.1, p.2 - 1))).add (hlim (p.1, p.2 + 1))).const_mul (1 / 4 : ℝ)
  have heq :
      (fun n ↦ u n p) =
      (fun n ↦ (1 / 4 : ℝ) *
        (u n (p.1 - 1, p.2) + u n (p.1 + 1, p.2) + u n (p.1, p.2 - 1) + u n (p.1, p.2 + 1))) := by
    ext n
    exact (hasDiscreteMeanValueAt_def _ _).mp ((hasDiscreteMeanValue_def _).mp (hu n) p)
  have hlimp := hlim p
  rw [heq] at hlimp
  exact tendsto_nhds_unique hlimp hrhs

/-! ### Bounded Discrete Harmonic Functions and Global Constancy -/

/-- The family of discrete harmonic functions on `ℤ × ℤ` taking values in `[0, 1]`. -/
def IsBoundedDiscreteHarmonic (f : ℤ × ℤ → ℝ) : Prop :=
  HasDiscreteMeanValue f ∧ ∀ p : ℤ × ℤ, f p ∈ Set.Icc (0 : ℝ) 1

theorem isBoundedDiscreteHarmonic_def (f : ℤ × ℤ → ℝ) :
    IsBoundedDiscreteHarmonic f ↔ HasDiscreteMeanValue f ∧ ∀ p : ℤ × ℤ, f p ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

@[simp]
theorem isBoundedDiscreteHarmonic_iff (f : ℤ × ℤ → ℝ) :
    IsBoundedDiscreteHarmonic f ↔ HasDiscreteMeanValue f ∧ ∀ p : ℤ × ℤ, f p ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

theorem IsBoundedDiscreteHarmonic.translate {f : ℤ × ℤ → ℝ} (a b : ℤ)
    (hf : IsBoundedDiscreteHarmonic f) :
    IsBoundedDiscreteHarmonic (fun p : ℤ × ℤ ↦ f (p.1 + a, p.2 + b)) :=
  ⟨hf.1.translate a b, fun p ↦ hf.2 (p.1 + a, p.2 + b)⟩

theorem IsBoundedDiscreteHarmonic.rotate90 {f : ℤ × ℤ → ℝ}
    (hf : IsBoundedDiscreteHarmonic f) :
    IsBoundedDiscreteHarmonic (fun p : ℤ × ℤ ↦ f (-p.2, p.1)) :=
  ⟨hf.1.rotate90, fun p ↦ hf.2 (-p.2, p.1)⟩

private def boundedDiffSet : Set ℝ :=
  {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)}

private theorem boundedDiffSet_nonempty : boundedDiffSet.Nonempty := by
  refine ⟨0, fun _ ↦ 0, ⟨hasDiscreteMeanValue_const 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  ring

private theorem boundedDiffSet_bddAbove : BddAbove boundedDiffSet := by
  refine ⟨1, ?_⟩
  rintro x ⟨g, hg, rfl⟩
  have h1 : g (1, 0) ≤ 1 := (hg.2 (1, 0)).2
  have h0 : 0 ≤ g (0, 0) := (hg.2 (0, 0)).1
  linarith

/-- Nonnegativity of the extremal nearest-neighbor difference `α` over `[0, 1]`-valued discrete
harmonic functions on `ℤ × ℤ`. -/
theorem sSup_boundedDiffSet_nonneg :
    0 ≤ sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)} :=
  le_csSup boundedDiffSet_bddAbove
    (show (0 : ℝ) ∈ boundedDiffSet from
      ⟨fun _ ↦ 0, ⟨hasDiscreteMeanValue_const 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, by ring⟩)

/-- Upper bound `α ≤ 1` for the extremal nearest-neighbor difference over `[0, 1]`-valued discrete
harmonic functions on `ℤ × ℤ`. -/
theorem sSup_boundedDiffSet_le_one :
    sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ,
      IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)} ≤ 1 := by
  refine csSup_le boundedDiffSet_nonempty ?_
  rintro x ⟨g, hg, rfl⟩
  linarith [(hg.2 (1, 0)).2, (hg.2 (0, 0)).1]

/-- Neighbor-difference bound: for every `f` with `IsBoundedDiscreteHarmonic f` and every pair of
adjacent lattice points `GridAdj p q`, `f q - f p ≤ α`, where
`α = sup {g(1, 0) - g(0, 0) | IsBoundedDiscreteHarmonic g}`. -/
theorem IsBoundedDiscreteHarmonic.sub_le_sSup_of_gridAdj {f : ℤ × ℤ → ℝ}
    (hf : IsBoundedDiscreteHarmonic f) {p q : ℤ × ℤ} (hadj : GridAdj p q) :
    f q - f p ≤
      sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)} := by
  let f₁ : ℤ × ℤ → ℝ := fun r ↦ f (r.1 + p.1, r.2 + p.2)
  have hf₁ : IsBoundedDiscreteHarmonic f₁ := hf.translate p.1 p.2
  rw [gridAdj_def] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · let f₂ : ℤ × ℤ → ℝ := fun r ↦ f₁ (-r.2, r.1)
    let f₃ : ℤ × ℤ → ℝ := fun r ↦ f₂ (-r.2, r.1)
    have hf₃ : IsBoundedDiscreteHarmonic f₃ := hf₁.rotate90.rotate90
    refine le_csSup boundedDiffSet_bddAbove ⟨f₃, hf₃, ?_⟩
    dsimp [f₃, f₂, f₁]
    congr 1 <;> congr 1 <;> ext <;> ring
  · refine le_csSup boundedDiffSet_bddAbove ⟨f₁, hf₁, ?_⟩
    dsimp [f₁]
    congr 1 <;> congr 1 <;> ext <;> ring
  · let f₂ : ℤ × ℤ → ℝ := fun r ↦ f₁ (-r.2, r.1)
    let f₃ : ℤ × ℤ → ℝ := fun r ↦ f₂ (-r.2, r.1)
    let f₄ : ℤ × ℤ → ℝ := fun r ↦ f₃ (-r.2, r.1)
    have hf₄ : IsBoundedDiscreteHarmonic f₄ := hf₁.rotate90.rotate90.rotate90
    refine le_csSup boundedDiffSet_bddAbove ⟨f₄, hf₄, ?_⟩
    dsimp [f₄, f₃, f₂, f₁]
    congr 1 <;> congr 1 <;> ext <;> ring
  · let f₂ : ℤ × ℤ → ℝ := fun r ↦ f₁ (-r.2, r.1)
    have hf₂ : IsBoundedDiscreteHarmonic f₂ := hf₁.rotate90
    refine le_csSup boundedDiffSet_bddAbove ⟨f₂, hf₂, ?_⟩
    dsimp [f₂, f₁]
    congr 1 <;> congr 1 <;> ext <;> ring

/-- Diagonal subsequence selection: there exists `f_ext` in the bounded discrete harmonic family
attaining the supremum `α = sup_{g} (g(1, 0) - g(0, 0))`. -/
theorem exists_extremal_bounded_discrete_harmonic :
    ∃ f_ext : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic f_ext ∧
      f_ext (1, 0) - f_ext (0, 0) =
        sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ,
          IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)} := by
  set α : ℝ :=
    sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)}
  obtain ⟨u, _, hu_tend, hu_mem⟩ :=
    exists_seq_tendsto_sSup boundedDiffSet_nonempty boundedDiffSet_bddAbove
  choose f_seq hf_seq hu_eq using hu_mem
  let K : Set (ℤ × ℤ → ℝ) := {g : ℤ × ℤ → ℝ | ∀ p : ℤ × ℤ, g p ∈ Set.Icc (0 : ℝ) 1}
  have hK_compact : IsCompact K := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hf_in_K : ∀ n : ℕ, f_seq n ∈ K := fun n p ↦ (hf_seq n).2 p
  obtain ⟨f_ext, hf_ext_K, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hf_in_K
  have hlim_pt : ∀ p : ℤ × ℤ,
      Filter.Tendsto (fun k ↦ f_seq (φ k) p) Filter.atTop (nhds (f_ext p)) :=
    tendsto_pi_nhds.mp hφ_tend
  have hf_ext_harm : HasDiscreteMeanValue f_ext :=
    hasDiscreteMeanValue_of_tendsto (fun k ↦ (hf_seq (φ k)).1) hlim_pt
  refine ⟨f_ext, ⟨hf_ext_harm, hf_ext_K⟩, ?_⟩
  have hdiff_lim :
      Filter.Tendsto (fun k ↦ f_seq (φ k) (1, 0) - f_seq (φ k) (0, 0))
        Filter.atTop (nhds (f_ext (1, 0) - f_ext (0, 0))) :=
    (hlim_pt (1, 0)).sub (hlim_pt (0, 0))
  have hdiff_alpha :
      Filter.Tendsto (fun k ↦ f_seq (φ k) (1, 0) - f_seq (φ k) (0, 0))
        Filter.atTop (nhds α) := by
    have heq : (fun k ↦ f_seq (φ k) (1, 0) - f_seq (φ k) (0, 0)) = u ∘ φ := by
      ext k
      exact (hu_eq (φ k)).symm
    rw [heq]
    exact hu_tend.comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hdiff_lim hdiff_alpha

private theorem boundedDiff_sSup_eq_zero :
    sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧
      x = g (1, 0) - g (0, 0)} = 0 := by
  set α : ℝ :=
    sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsBoundedDiscreteHarmonic g ∧ x = g (1, 0) - g (0, 0)}
  have hα_nonneg : 0 ≤ α := sSup_boundedDiffSet_nonneg
  obtain ⟨f_ext, hf_ext, hα_eq⟩ := exists_extremal_bounded_discrete_harmonic
  let g : ℤ × ℤ → ℝ := fun p ↦ f_ext (p.1 + 1, p.2) - f_ext p
  have hg_harm : HasDiscreteMeanValue g := by
    simpa [g] using (hf_ext.1.translate 1 0).sub hf_ext.1
  have hg_zero : g (0, 0) = α := by
    dsimp [g]
    exact hα_eq
  have hg_max : ∀ p : ℤ × ℤ, g p ≤ g (0, 0) := by
    intro p
    rw [hg_zero]
    refine hf_ext.sub_le_sSup_of_gridAdj ?_
    rw [gridAdj_def]
    right; left; rfl
  have hg_const : ∀ p : ℤ × ℤ, g p = α := by
    intro p
    rw [discrete_max_principle hg_harm ⟨(0, 0), hg_max⟩ p (0, 0), hg_zero]
  have htele : ∀ m : ℕ, f_ext ((m : ℤ), 0) - f_ext (0, 0) = (m : ℝ) * α := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep : f_ext (((k + 1 : ℕ) : ℤ), 0) - f_ext ((k : ℤ), 0) = α := by
        have hgk := hg_const ((k : ℤ), 0)
        dsimp [g] at hgk
        push_cast
        exact hgk
      push_cast at hstep ⊢
      linarith
  have hm_bound : ∀ m : ℕ, (m : ℝ) * α ≤ 1 := by
    intro m
    have h1 : f_ext ((m : ℤ), 0) ≤ 1 := (hf_ext.2 ((m : ℤ), 0)).2
    have h0 : 0 ≤ f_ext (0, 0) := (hf_ext.2 (0, 0)).1
    linarith [htele m]
  by_contra hne
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α)
  have hgt : 1 < (m : ℝ) * α := (div_lt_iff₀ hα_pos).mp hm
  linarith [hm_bound m]

/-- Every function on `ℤ × ℤ` with the discrete mean value property and values in `[0, 1]` is
constant. -/
theorem problem1_bounded_discrete_harmonic_const {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hb : ∀ p : ℤ × ℤ, f p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ p q : ℤ × ℤ, f p = f q := by
  have hbf : IsBoundedDiscreteHarmonic f := ⟨hf, hb⟩
  have hadj_eq : ∀ p q : ℤ × ℤ, GridAdj p q → f p = f q := by
    intro p q hadj
    have h1 : f q - f p ≤ 0 := boundedDiff_sSup_eq_zero ▸ hbf.sub_le_sSup_of_gridAdj hadj
    have h2 : f p - f q ≤ 0 := boundedDiff_sSup_eq_zero ▸ hbf.sub_le_sSup_of_gridAdj hadj.symm
    linarith
  intro p q
  have hwalk := gridWalkIn_univ p q
  rw [gridWalkIn_iff] at hwalk
  induction hwalk with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hadj_eq _ _ hstep.2.2)

/-- Bounded discrete Liouville theorem: every bounded function on `ℤ × ℤ` with the discrete mean
value property is constant. -/
theorem bdd_discrete_harmonic_const {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hb : ∃ a b : ℝ, ∀ p : ℤ × ℤ, f p ∈ Set.Icc a b) :
    ∀ p q : ℤ × ℤ, f p = f q := by
  rcases hb with ⟨a, b, hab⟩
  by_cases hba : b ≤ a
  · intro p q
    have hp : f p = a := le_antisymm ((hab p).2.trans hba) (hab p).1
    have hq : f q = a := le_antisymm ((hab q).2.trans hba) (hab q).1
    rw [hp, hq]
  · push Not at hba
    have hba_pos : 0 < b - a := sub_pos.mpr hba
    let g : ℤ × ℤ → ℝ := (b - a)⁻¹ • (f - fun _ ↦ a)
    have hg_harm : HasDiscreteMeanValue g :=
      (hf.sub (hasDiscreteMeanValue_const a)).smul (b - a)⁻¹
    have hg_unit : ∀ p : ℤ × ℤ, g p ∈ Set.Icc (0 : ℝ) 1 := by
      intro p
      dsimp [g]
      refine ⟨mul_nonneg (inv_nonneg.mpr hba_pos.le) (sub_nonneg.mpr (hab p).1), ?_⟩
      rw [inv_mul_le_iff₀ hba_pos]
      linarith [(hab p).2]
    intro p q
    have hgpq := problem1_bounded_discrete_harmonic_const hg_harm hg_unit p q
    dsimp [g] at hgpq
    have hsub := mul_left_cancel₀ (inv_ne_zero hba_pos.ne') hgpq
    linarith

/-! ### Positive Discrete Harmonic Functions and Global Constancy -/

/-- The family of strictly positive discrete harmonic functions on `ℤ × ℤ` normalized by
`f(0, 0) = 1`. -/
def IsNormalizedPosDiscreteHarmonic (f : ℤ × ℤ → ℝ) : Prop :=
  HasDiscreteMeanValue f ∧ (∀ p : ℤ × ℤ, 0 < f p) ∧ f (0, 0) = 1

theorem isNormalizedPosDiscreteHarmonic_def (f : ℤ × ℤ → ℝ) :
    IsNormalizedPosDiscreteHarmonic f ↔
      HasDiscreteMeanValue f ∧ (∀ p : ℤ × ℤ, 0 < f p) ∧ f (0, 0) = 1 :=
  Iff.rfl

@[simp]
theorem isNormalizedPosDiscreteHarmonic_iff (f : ℤ × ℤ → ℝ) :
    IsNormalizedPosDiscreteHarmonic f ↔
      HasDiscreteMeanValue f ∧ (∀ p : ℤ × ℤ, 0 < f p) ∧ f (0, 0) = 1 :=
  Iff.rfl

theorem IsNormalizedPosDiscreteHarmonic.rotate90 {f : ℤ × ℤ → ℝ}
    (hf : IsNormalizedPosDiscreteHarmonic f) :
    IsNormalizedPosDiscreteHarmonic (fun p : ℤ × ℤ ↦ f (-p.2, p.1)) :=
  ⟨hf.1.rotate90, fun p ↦ hf.2.1 (-p.2, p.1), by simpa using hf.2.2⟩

private theorem isNormalizedPos_translate_scale {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hpos : ∀ p : ℤ × ℤ, 0 < f p) (p : ℤ × ℤ) :
    IsNormalizedPosDiscreteHarmonic
      ((f p)⁻¹ • (fun r : ℤ × ℤ ↦ f (r.1 + p.1, r.2 + p.2))) := by
  refine ⟨(hf.translate p.1 p.2).smul (f p)⁻¹, fun r ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hpos p)) (hpos _)
  · simp only [Pi.smul_apply, smul_eq_mul, zero_add]
    exact inv_mul_cancel₀ (hpos p).ne'

/-- Harnack growth bound: every nonnegative discrete harmonic function on `ℤ × ℤ` satisfies
`f(i, j) ≤ 4^(|i| + |j|) f(0, 0)`. -/
theorem pos_discrete_harmonic_le_four_pow {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hnonneg : ∀ p : ℤ × ℤ, 0 ≤ f p) (p : ℤ × ℤ) :
    f p ≤ (4 : ℝ) ^ (p.1.natAbs + p.2.natAbs) * f (0, 0) := by
  suffices h : ∀ n : ℕ, ∀ q : ℤ × ℤ, q.1.natAbs + q.2.natAbs = n →
      f q ≤ (4 : ℝ) ^ n * f (0, 0) from
    h (p.1.natAbs + p.2.natAbs) p rfl
  intro n
  induction n with
  | zero =>
    intro q hq
    have hq1 : q.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hq2 : q.2 = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hq0 : q = (0, 0) := Prod.ext hq1 hq2
    subst hq0
    simp
  | succ k ih =>
    intro q hq
    by_cases hq1 : 0 < q.1.natAbs
    · rcases lt_trichotomy q.1 0 with hneg | hzero | hpos
      · have hstep : (q.1 + 1).natAbs + q.2.natAbs = k := by omega
        have hmean := (hasDiscreteMeanValueAt_def f (q.1 + 1, q.2)).mp
          ((hasDiscreteMeanValue_def f).mp hf (q.1 + 1, q.2))
        have hsub : (q.1 + 1 - 1, q.2) = q := by ext <;> ring
        rw [hsub] at hmean
        have hle4 : f q ≤ 4 * f (q.1 + 1, q.2) := by
          linarith [hnonneg (q.1 + 1 + 1, q.2), hnonneg (q.1 + 1, q.2 - 1),
            hnonneg (q.1 + 1, q.2 + 1)]
        calc
          f q ≤ 4 * f (q.1 + 1, q.2) := hle4
          _ ≤ 4 * ((4 : ℝ) ^ k * f (0, 0)) := by gcongr; exact ih (q.1 + 1, q.2) hstep
          _ = (4 : ℝ) ^ (k + 1) * f (0, 0) := by ring
      · omega
      · have hstep : (q.1 - 1).natAbs + q.2.natAbs = k := by omega
        have hmean := (hasDiscreteMeanValueAt_def f (q.1 - 1, q.2)).mp
          ((hasDiscreteMeanValue_def f).mp hf (q.1 - 1, q.2))
        have hadd : (q.1 - 1 + 1, q.2) = q := by ext <;> ring
        rw [hadd] at hmean
        have hle4 : f q ≤ 4 * f (q.1 - 1, q.2) := by
          linarith [hnonneg (q.1 - 1 - 1, q.2), hnonneg (q.1 - 1, q.2 - 1),
            hnonneg (q.1 - 1, q.2 + 1)]
        calc
          f q ≤ 4 * f (q.1 - 1, q.2) := hle4
          _ ≤ 4 * ((4 : ℝ) ^ k * f (0, 0)) := by gcongr; exact ih (q.1 - 1, q.2) hstep
          _ = (4 : ℝ) ^ (k + 1) * f (0, 0) := by ring
    · have hq2 : 0 < q.2.natAbs := by omega
      rcases lt_trichotomy q.2 0 with hneg | hzero | hpos
      · have hstep : q.1.natAbs + (q.2 + 1).natAbs = k := by omega
        have hmean := (hasDiscreteMeanValueAt_def f (q.1, q.2 + 1)).mp
          ((hasDiscreteMeanValue_def f).mp hf (q.1, q.2 + 1))
        have hsub : (q.1, q.2 + 1 - 1) = q := by ext <;> ring
        rw [hsub] at hmean
        have hle4 : f q ≤ 4 * f (q.1, q.2 + 1) := by
          linarith [hnonneg (q.1 - 1, q.2 + 1), hnonneg (q.1 + 1, q.2 + 1),
            hnonneg (q.1, q.2 + 1 + 1)]
        calc
          f q ≤ 4 * f (q.1, q.2 + 1) := hle4
          _ ≤ 4 * ((4 : ℝ) ^ k * f (0, 0)) := by gcongr; exact ih (q.1, q.2 + 1) hstep
          _ = (4 : ℝ) ^ (k + 1) * f (0, 0) := by ring
      · omega
      · have hstep : q.1.natAbs + (q.2 - 1).natAbs = k := by omega
        have hmean := (hasDiscreteMeanValueAt_def f (q.1, q.2 - 1)).mp
          ((hasDiscreteMeanValue_def f).mp hf (q.1, q.2 - 1))
        have hadd : (q.1, q.2 - 1 + 1) = q := by ext <;> ring
        rw [hadd] at hmean
        have hle4 : f q ≤ 4 * f (q.1, q.2 - 1) := by
          linarith [hnonneg (q.1 - 1, q.2 - 1), hnonneg (q.1 + 1, q.2 - 1),
            hnonneg (q.1, q.2 - 1 - 1)]
        calc
          f q ≤ 4 * f (q.1, q.2 - 1) := hle4
          _ ≤ 4 * ((4 : ℝ) ^ k * f (0, 0)) := by gcongr; exact ih (q.1, q.2 - 1) hstep
          _ = (4 : ℝ) ^ (k + 1) * f (0, 0) := by ring

private def normRatioSet : Set ℝ :=
  {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsNormalizedPosDiscreteHarmonic g ∧ x = g (1, 0)}

private theorem normRatioSet_nonempty : normRatioSet.Nonempty :=
  ⟨1, fun _ ↦ 1, ⟨hasDiscreteMeanValue_const 1, fun _ ↦ zero_lt_one, rfl⟩, rfl⟩

private theorem normRatioSet_bddAbove : BddAbove normRatioSet := by
  refine ⟨4, ?_⟩
  rintro x ⟨g, hg, rfl⟩
  have hb := pos_discrete_harmonic_le_four_pow hg.1 (fun p ↦ (hg.2.1 p).le) (1, 0)
  rw [hg.2.2] at hb
  simpa using hb

private theorem one_le_sSup_normRatioSet : 1 ≤ sSup normRatioSet :=
  le_csSup normRatioSet_bddAbove
    ⟨fun _ ↦ 1, ⟨hasDiscreteMeanValue_const 1, fun _ ↦ zero_lt_one, rfl⟩, rfl⟩

private theorem pos_neighbor_ratio_le_sSup {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hpos : ∀ p : ℤ × ℤ, 0 < f p)
    {p q : ℤ × ℤ} (hadj : GridAdj p q) :
    f q ≤ sSup normRatioSet * f p := by
  have hp_pos : 0 < f p := hpos p
  suffices hdiv : (f p)⁻¹ * f q ≤ sSup normRatioSet by
    have hmul := mul_le_mul_of_nonneg_left hdiv hp_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_comm] at hmul
  let g₁ := (f p)⁻¹ • (fun r : ℤ × ℤ ↦ f (r.1 + p.1, r.2 + p.2))
  have hg₁ : IsNormalizedPosDiscreteHarmonic g₁ := isNormalizedPos_translate_scale hf hpos p
  rw [gridAdj_def] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · refine le_csSup normRatioSet_bddAbove ⟨_, hg₁.rotate90.rotate90, ?_⟩
    dsimp [g₁]
    congr 2; ext <;> ring
  · refine le_csSup normRatioSet_bddAbove ⟨g₁, hg₁, ?_⟩
    dsimp [g₁]
    congr 2; ext <;> ring
  · refine le_csSup normRatioSet_bddAbove ⟨_, hg₁.rotate90.rotate90.rotate90, ?_⟩
    dsimp [g₁]
    congr 2; ext <;> ring
  · refine le_csSup normRatioSet_bddAbove ⟨_, hg₁.rotate90, ?_⟩
    dsimp [g₁]
    congr 2; ext <;> ring

/-- Diagonal subsequence selection: there exists `f_ext` in the normalized positive discrete
harmonic family attaining `β = sup_{g} g(1, 0)`. -/
theorem exists_extremal_pos_discrete_harmonic :
    ∃ f_ext : ℤ × ℤ → ℝ, IsNormalizedPosDiscreteHarmonic f_ext ∧
      f_ext (1, 0) =
        sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsNormalizedPosDiscreteHarmonic g ∧ x = g (1, 0)} := by
  set β : ℝ :=
    sSup {x : ℝ | ∃ g : ℤ × ℤ → ℝ, IsNormalizedPosDiscreteHarmonic g ∧ x = g (1, 0)}
  obtain ⟨u, _, hu_tend, hu_mem⟩ :=
    exists_seq_tendsto_sSup normRatioSet_nonempty normRatioSet_bddAbove
  have hu_ex : ∀ n : ℕ, ∃ g : ℤ × ℤ → ℝ,
      IsNormalizedPosDiscreteHarmonic g ∧ u n = g (1, 0) := fun n ↦ hu_mem n
  choose f_seq hf_seq hu_eq using hu_ex
  let K : Set (ℤ × ℤ → ℝ) :=
    {g : ℤ × ℤ → ℝ | ∀ p : ℤ × ℤ, g p ∈ Set.Icc (0 : ℝ) ((4 : ℝ) ^ (p.1.natAbs + p.2.natAbs))}
  have hK_compact : IsCompact K := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hf_in_K : ∀ n : ℕ, f_seq n ∈ K := by
    intro n p
    refine ⟨(hf_seq n).2.1 p |>.le, ?_⟩
    have hb := pos_discrete_harmonic_le_four_pow (hf_seq n).1 (fun r ↦ (hf_seq n).2.1 r |>.le) p
    rwa [(hf_seq n).2.2, mul_one] at hb
  obtain ⟨f_ext, hf_ext_K, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hf_in_K
  have hlim_pt : ∀ p : ℤ × ℤ,
      Filter.Tendsto (fun k ↦ f_seq (φ k) p) Filter.atTop (nhds (f_ext p)) :=
    tendsto_pi_nhds.mp hφ_tend
  have hf_ext_harm : HasDiscreteMeanValue f_ext :=
    hasDiscreteMeanValue_of_tendsto (fun k ↦ (hf_seq (φ k)).1) hlim_pt
  have hf_ext_zero : f_ext (0, 0) = 1 := by
    have hconst : (fun k ↦ f_seq (φ k) (0, 0)) = fun _ ↦ 1 := by
      ext k
      exact (hf_seq (φ k)).2.2
    have hlim0 := hlim_pt (0, 0)
    rw [hconst] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hf_ext_pos : ∀ p : ℤ × ℤ, 0 < f_ext p := by
    intro p
    by_contra hle
    push Not at hle
    have hp0 : f_ext p = 0 := le_antisymm hle (hf_ext_K p).1
    have hmin : ∀ q : ℤ × ℤ, f_ext p ≤ f_ext q := fun q ↦ hp0 ▸ (hf_ext_K q).1
    have h00 := discrete_min_principle hf_ext_harm ⟨p, hmin⟩ (0, 0) p
    linarith
  refine ⟨f_ext, ⟨hf_ext_harm, hf_ext_pos, hf_ext_zero⟩, ?_⟩
  have hbeta_lim :
      Filter.Tendsto (fun k ↦ f_seq (φ k) (1, 0)) Filter.atTop (nhds β) := by
    have heq : (fun k ↦ f_seq (φ k) (1, 0)) = u ∘ φ := by
      ext k
      exact (hu_eq (φ k)).symm
    rw [heq]
    exact hu_tend.comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique (hlim_pt (1, 0)) hbeta_lim

private theorem extremal_four_neighbor_eq {f : ℤ × ℤ → ℝ} {β : ℝ}
    (hf : HasDiscreteMeanValue f)
    (hub : ∀ p q : ℤ × ℤ, GridAdj p q → f q ≤ β * f p)
    {p : ℤ × ℤ} (hp : f (p.1 + 1, p.2) = β * f p) :
    f (p.1 + 2, p.2) = β * f (p.1 + 1, p.2) ∧
      f (p.1 + 1, p.2 + 1) = β * f (p.1, p.2 + 1) ∧
      f (p.1 + 1, p.2 - 1) = β * f (p.1, p.2 - 1) ∧
      f (p.1, p.2) = β * f (p.1 - 1, p.2) := by
  have hm1 := (hasDiscreteMeanValueAt_def f (p.1 + 1, p.2)).mp
    ((hasDiscreteMeanValue_def f).mp hf (p.1 + 1, p.2))
  have hm0 := (hasDiscreteMeanValueAt_def f p).mp ((hasDiscreteMeanValue_def f).mp hf p)
  dsimp only at hm1
  have hsub : (p.1 + 1 - 1, p.2) = p := by ext <;> ring
  have hadd : (p.1 + 1 + 1, p.2) = (p.1 + 2, p.2) := by ext <;> ring
  rw [hsub, hadd] at hm1
  have h1 : f (p.1 + 2, p.2) ≤ β * f (p.1 + 1, p.2) :=
    hub _ _ (by rw [gridAdj_def]; right; left; ext <;> ring)
  have h2 : f (p.1 + 1, p.2 + 1) ≤ β * f (p.1, p.2 + 1) :=
    hub _ _ (by rw [gridAdj_def]; right; left; rfl)
  have h3 : f (p.1 + 1, p.2 - 1) ≤ β * f (p.1, p.2 - 1) :=
    hub _ _ (by rw [gridAdj_def]; right; left; rfl)
  have h4 : f p ≤ β * f (p.1 - 1, p.2) :=
    hub _ _ (by rw [gridAdj_def]; right; left; ext <;> ring)
  have hsum :
      f p + f (p.1 + 2, p.2) + f (p.1 + 1, p.2 - 1) + f (p.1 + 1, p.2 + 1) =
        β * f (p.1 - 1, p.2) + β * f (p.1 + 1, p.2) +
          β * f (p.1, p.2 - 1) + β * f (p.1, p.2 + 1) := by
    have h4_1 : 4 * f (p.1 + 1, p.2) =
        f p + f (p.1 + 2, p.2) + f (p.1 + 1, p.2 - 1) + f (p.1 + 1, p.2 + 1) := by
      linarith [hm1]
    have h4_0 : 4 * f p =
        f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1) := by
      linarith [hm0]
    calc
      f p + f (p.1 + 2, p.2) + f (p.1 + 1, p.2 - 1) + f (p.1 + 1, p.2 + 1)
        = 4 * f (p.1 + 1, p.2) := h4_1.symm
      _ = β * (4 * f p) := by rw [hp]; ring
      _ = β * (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1)) := by
        rw [h4_0]
      _ = β * f (p.1 - 1, p.2) + β * f (p.1 + 1, p.2) +
            β * f (p.1, p.2 - 1) + β * f (p.1, p.2 + 1) := by ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem extremal_separation_of_vars {f : ℤ × ℤ → ℝ} {β : ℝ}
    (hf : HasDiscreteMeanValue f) (hβ_pos : 0 < β)
    (hub : ∀ p q : ℤ × ℤ, GridAdj p q → f q ≤ β * f p)
    (h00 : f (1, 0) = β * f (0, 0)) :
    ∀ i j : ℤ, f (i, j) = f (0, j) * β ^ i := by
  have hcol0_pos : ∀ n : ℕ, f (1, (n : ℤ)) = β * f (0, (n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using h00
    | succ k ih =>
      have h := (extremal_four_neighbor_eq hf hub (p := (0, (k : ℤ))) ih).2.1
      push_cast
      exact h
  have hcol0_neg : ∀ n : ℕ, f (1, -(n : ℤ)) = β * f (0, -(n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using h00
    | succ k ih =>
      have h := (extremal_four_neighbor_eq hf hub (p := (0, -(k : ℤ))) ih).2.2.1
      dsimp only at h
      have h1 : ((0 : ℤ) + 1, -(k : ℤ) - 1) = (1, -((k + 1 : ℕ) : ℤ)) := by
        ext <;> push_cast; ring
      have h0 : ((0 : ℤ), -(k : ℤ) - 1) = (0, -((k + 1 : ℕ) : ℤ)) := by
        ext <;> push_cast; ring
      rw [h1, h0] at h
      exact h
  have hcol0 : ∀ j : ℤ, f (1, j) = β * f (0, j) := by
    intro j
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact hcol0_pos n
    · exact hcol0_neg n
  intro i j
  have hrow_step : ∀ a : ℤ, f (a + 1, j) = β * f (a, j) := by
    intro a
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · induction n with
      | zero => simpa using hcol0 j
      | succ k ih =>
        have h := (extremal_four_neighbor_eq hf hub (p := ((k : ℤ), j)) ih).1
        have h2 : ((k : ℤ) + 2, j) = (((k + 1 : ℕ) : ℤ) + 1, j) := by
          ext <;> push_cast <;> ring
        have h1 : ((k : ℤ) + 1, j) = (((k + 1 : ℕ) : ℤ), j) := by
          ext <;> push_cast <;> ring
        rw [h2, h1] at h
        exact h
    · induction n with
      | zero => simpa using hcol0 j
      | succ k ih =>
        have h := (extremal_four_neighbor_eq hf hub (p := (-(k : ℤ), j)) ih).2.2.2
        dsimp only at h
        have h1 : (-(k : ℤ), j) = (-((k + 1 : ℕ) : ℤ) + 1, j) := by
          ext <;> push_cast <;> ring
        have h0 : (-(k : ℤ) - 1, j) = (-((k + 1 : ℕ) : ℤ), j) := by
          ext <;> push_cast <;> ring
        rw [h1, h0] at h
        exact h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [zpow_natCast, pow_succ, ← mul_assoc, ← zpow_natCast, ← ih]
      have h1 : (((k + 1 : ℕ) : ℤ), j) = ((k : ℤ) + 1, j) := by ext <;> push_cast <;> ring
      rw [h1, hrow_step (k : ℤ), mul_comm]
  · induction n with
    | zero => simp
    | succ k ih =>
      have hk : f (-(k : ℤ), j) = β * f (-((k + 1 : ℕ) : ℤ), j) := by
        have h1 : (-(k : ℤ), j) = (-((k + 1 : ℕ) : ℤ) + 1, j) := by
          ext <;> push_cast <;> ring
        rw [h1]
        exact hrow_step (-((k + 1 : ℕ) : ℤ))
      rw [ih] at hk
      rw [zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, ← mul_assoc, ← zpow_natCast, ← zpow_neg]
      have hcancel := mul_left_cancel₀ hβ_pos.ne'
        (show β * f (-((k + 1 : ℕ) : ℤ), j) = β * (f (0, j) * β⁻¹ * β ^ (-(k : ℤ))) by
          calc
            β * f (-((k + 1 : ℕ) : ℤ), j) = f (0, j) * β ^ (-(k : ℤ)) := hk.symm
            _ = f (0, j) * (β * β⁻¹) * β ^ (-(k : ℤ)) := by
              rw [mul_inv_cancel₀ hβ_pos.ne', mul_one]
            _ = β * (f (0, j) * β⁻¹ * β ^ (-(k : ℤ))) := by ring)
      exact hcancel

/-- Constancy of strictly positive concave sequences on `ℤ`: if `γ : ℤ → ℝ` satisfies
`0 < γ j` and `γ (j - 1) + γ (j + 1) ≤ 2 * γ j` for all `j : ℤ`, then `γ` is constant. -/
theorem const_of_pos_concave_int {γ : ℤ → ℝ}
    (hpos : ∀ j : ℤ, 0 < γ j)
    (hconc : ∀ j : ℤ, γ (j - 1) + γ (j + 1) ≤ 2 * γ j) :
    ∀ j k : ℤ, γ j = γ k := by
  let d : ℤ → ℝ := fun j ↦ γ (j + 1) - γ j
  have hd_anti : ∀ j : ℤ, d (j + 1) ≤ d j := by
    intro j
    have hc := hconc (j + 1)
    have hsub : j + 1 - 1 = j := by ring
    have hadd : j + 1 + 1 = j + 2 := by ring
    rw [hsub] at hc
    dsimp [d]
    rw [hadd] at hc ⊢
    linarith
  have hd_anti_nat : ∀ (j : ℤ) (n : ℕ), d (j + (n : ℤ)) ≤ d j := by
    intro j n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : j + ((k + 1 : ℕ) : ℤ) = (j + (k : ℤ)) + 1 := by push_cast; ring
      rw [h1]
      exact (hd_anti _).trans ih
  have htele_upper : ∀ (j : ℤ) (n : ℕ), γ (j + (n : ℤ)) - γ j ≤ (n : ℝ) * d j := by
    intro j n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : j + ((k + 1 : ℕ) : ℤ) = (j + (k : ℤ)) + 1 := by push_cast; ring
      have hstep : d (j + (k : ℤ)) ≤ d j := hd_anti_nat j k
      have hd_def : d (j + (k : ℤ)) = γ (j + (k : ℤ) + 1) - γ (j + (k : ℤ)) := rfl
      rw [h1]
      push_cast
      linarith
  have htele_neg : ∀ (j : ℤ) (n : ℕ), (n : ℝ) * d j ≤ γ j - γ (j - (n : ℤ)) := by
    intro j n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : j - ((k + 1 : ℕ) : ℤ) = (j - (k : ℤ)) - 1 := by push_cast; ring
      have h2 : (j - (k : ℤ)) - 1 + ((k + 1 : ℕ) : ℤ) = j := by push_cast; ring
      have hd_ge : d j ≤ d ((j - (k : ℤ)) - 1) := by
        have hd := hd_anti_nat ((j - (k : ℤ)) - 1) (k + 1)
        rwa [h2] at hd
      have hd_def : d ((j - (k : ℤ)) - 1) = γ (j - (k : ℤ)) - γ ((j - (k : ℤ)) - 1) := by
        dsimp [d]
        ring_nf
      rw [h1]
      push_cast
      linarith
  have hd_zero : ∀ j : ℤ, d j = 0 := by
    intro j
    rcases lt_trichotomy (d j) 0 with hneg | hzero | hpos_d
    · have hpos' : 0 < -d j := neg_pos.mpr hneg
      obtain ⟨n, hn⟩ := exists_nat_gt (γ j / (-d j))
      have hgt : γ j < (n : ℝ) * (-d j) := (div_lt_iff₀ hpos').mp hn
      have hneg_mul : (n : ℝ) * (-d j) = -((n : ℝ) * d j) := mul_neg _ _
      have h1 : γ (j + (n : ℤ)) - γ j ≤ (n : ℝ) * d j := htele_upper j n
      have h2 := hpos (j + (n : ℤ))
      linarith
    · exact hzero
    · obtain ⟨n, hn⟩ := exists_nat_gt (γ j / d j)
      have hgt : γ j < (n : ℝ) * d j := (div_lt_iff₀ hpos_d).mp hn
      have hmul : (n : ℝ) * d j ≤ γ j - γ (j - (n : ℤ)) := htele_neg j n
      have h2 := hpos (j - (n : ℤ))
      linarith [hmul, h2, hgt]
  have hstep1 : ∀ j : ℤ, γ (j + 1) = γ j := by
    intro j
    have h := hd_zero j
    dsimp [d] at h
    linarith
  have hshift : ∀ (j : ℤ) (n : ℕ), γ (j + (n : ℤ)) = γ j := by
    intro j n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : j + ((k + 1 : ℕ) : ℤ) = (j + (k : ℤ)) + 1 := by push_cast; ring
      rw [h1, hstep1, ih]
  intro j k
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (k - j)
  · have hk : k = j + (n : ℤ) := by linarith
    rw [hk, hshift]
  · have hj : j = k + (n : ℤ) := by linarith
    rw [hj, hshift]

private theorem two_le_add_inv {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  have hmul : 2 * x ≤ (x + x⁻¹) * x := by
    rw [add_mul, inv_mul_cancel₀ hx.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hx

private theorem normRatio_sSup_eq_one : sSup normRatioSet = 1 := by
  set β : ℝ := sSup normRatioSet
  have hβ_ge : 1 ≤ β := one_le_sSup_normRatioSet
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge
  obtain ⟨f_ext, hf_ext, hβ_eq⟩ := exists_extremal_pos_discrete_harmonic
  have h00 : f_ext (1, 0) = β * f_ext (0, 0) := by
    rw [hf_ext.2.2, mul_one]
    exact hβ_eq
  have hsep : ∀ i j : ℤ, f_ext (i, j) = f_ext (0, j) * β ^ i :=
    extremal_separation_of_vars hf_ext.1 hβ_pos
      (fun p q hadj ↦ pos_neighbor_ratio_le_sSup hf_ext.1 hf_ext.2.1 hadj) h00
  let γ : ℤ → ℝ := fun j ↦ f_ext (0, j)
  have hγ_pos : ∀ j : ℤ, 0 < γ j := fun j ↦ hf_ext.2.1 (0, j)
  have hγ_eq : ∀ j : ℤ, 4 * γ j = γ j * (β⁻¹ + β) + γ (j - 1) + γ (j + 1) := by
    intro j
    have hm := (hasDiscreteMeanValueAt_def f_ext (0, j)).mp
      ((hasDiscreteMeanValue_def f_ext).mp hf_ext.1 (0, j))
    have hm1 : f_ext (-1, j) = γ j * β⁻¹ := by
      have h := hsep (-1) j
      simpa [γ] using h
    have hp1 : f_ext (1, j) = γ j * β := by
      have h := hsep 1 j
      simpa [γ] using h
    dsimp [γ] at hm ⊢
    rw [hm1, hp1] at hm
    dsimp [γ] at hm
    linarith
  have hγ_conc : ∀ j : ℤ, γ (j - 1) + γ (j + 1) ≤ 2 * γ j := by
    intro j
    have h2 : 2 ≤ β⁻¹ + β := by linarith [two_le_add_inv hβ_pos]
    have hmul : 2 * γ j ≤ γ j * (β⁻¹ + β) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (hγ_pos j).le
    linarith [hγ_eq j]
  have hγ_const : ∀ j k : ℤ, γ j = γ k := const_of_pos_concave_int hγ_pos hγ_conc
  have h0_eq := hγ_eq 0
  rw [hγ_const (0 - 1) 0, hγ_const (0 + 1) 0] at h0_eq
  have hinv_add : β⁻¹ + β = 2 := mul_left_cancel₀ (hγ_pos 0).ne' (by linarith)
  have hsq : (β - 1) ^ 2 = 0 := by
    have hmul : (β⁻¹ + β) * β = 2 * β := by rw [hinv_add]
    rw [add_mul, inv_mul_cancel₀ hβ_pos.ne'] at hmul
    linarith [show (β - 1) ^ 2 = β ^ 2 - 2 * β + 1 by ring, show β * β = β ^ 2 by ring]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every nonnegative function on `ℤ × ℤ` with the discrete mean value property is constant. -/
theorem problem2_nonneg_discrete_harmonic_const {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hnonneg : ∀ p : ℤ × ℤ, 0 ≤ f p) :
    ∀ p q : ℤ × ℤ, f p = f q := by
  by_cases h00 : f (0, 0) = 0
  · exact discrete_min_principle hf ⟨(0, 0), fun p ↦ h00 ▸ hnonneg p⟩
  · have hpos : ∀ p : ℤ × ℤ, 0 < f p := by
      intro p
      by_contra hle
      push Not at hle
      have hp0 : f p = 0 := le_antisymm hle (hnonneg p)
      have h0p := discrete_min_principle hf ⟨p, fun q ↦ hp0 ▸ hnonneg q⟩ (0, 0) p
      exact h00 (h0p.trans hp0)
    have hadj_eq : ∀ p q : ℤ × ℤ, GridAdj p q → f p = f q := by
      intro p q hadj
      have h1 : f q ≤ f p := by
        simpa [normRatio_sSup_eq_one] using pos_neighbor_ratio_le_sSup hf hpos hadj
      have h2 : f p ≤ f q := by
        simpa [normRatio_sSup_eq_one] using pos_neighbor_ratio_le_sSup hf hpos hadj.symm
      exact le_antisymm h2 h1
    intro p q
    have hwalk := gridWalkIn_univ p q
    rw [gridWalkIn_iff] at hwalk
    induction hwalk with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hadj_eq _ _ hstep.2.2)

/-! ### Higher-Dimensional Lattice Generalization (`ℤ^d`) -/

private def IsPartialExpLatticeHarmonic {d : ℕ} (r : ℕ) (β : Fin d → ℝ)
    (g : (Fin d → ℤ) → ℝ) : Prop :=
  HasLatticeMeanValue g ∧ (∀ x : Fin d → ℤ, 0 < g x) ∧ g 0 = 1 ∧
    ∀ k : Fin d, (k : ℕ) < r → ∀ x : Fin d → ℤ, g (x + Pi.single k 1) = β k * g x

private theorem lattice_min_principle {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : HasLatticeMeanValue f) (hmin : ∃ x₀ : Fin d → ℤ, ∀ x : Fin d → ℤ, f x₀ ≤ f x) :
    ∀ x y : Fin d → ℤ, f x = f y := by
  rcases hasLatticeMeanValue_def f |>.mp hf with ⟨_, hmean⟩
  rcases hmin with ⟨x₀, hx₀⟩
  have hstep_pos : ∀ {x : Fin d → ℤ}, f x = f x₀ → ∀ k : Fin d,
      f (x + Pi.single k 1) = f x₀ := by
    intro x hx k
    have hsum_eq :
        ∑ j ∈ Finset.univ, (f (x - Pi.single j 1) + f (x + Pi.single j 1)) =
          ∑ _j ∈ (Finset.univ : Finset (Fin d)), (f x₀ + f x₀) := by
      have hm := hmean x
      rw [hx] at hm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_ne : (2 * (d : ℝ)) ≠ 0 := by
        have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        positivity
      have hm2 : 2 * (d : ℝ) * f x₀ =
          ∑ j : Fin d, (f (x - Pi.single j 1) + f (x + Pi.single j 1)) := by
        rw [hm]
        field_simp [hd_ne]
      linarith
    have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦
      add_le_add (hx₀ _) (hx₀ _))).mp hsum_eq.symm k (Finset.mem_univ k)
    linarith [hx₀ (x - Pi.single k 1), hx₀ (x + Pi.single k 1)]
  have hstep_neg : ∀ {x : Fin d → ℤ}, f x = f x₀ → ∀ k : Fin d,
      f (x - Pi.single k 1) = f x₀ := by
    intro x hx k
    have hsum_eq :
        ∑ j ∈ Finset.univ, (f (x - Pi.single j 1) + f (x + Pi.single j 1)) =
          ∑ _j ∈ (Finset.univ : Finset (Fin d)), (f x₀ + f x₀) := by
      have hm := hmean x
      rw [hx] at hm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_ne : (2 * (d : ℝ)) ≠ 0 := by
        have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        positivity
      have hm2 : 2 * (d : ℝ) * f x₀ =
          ∑ j : Fin d, (f (x - Pi.single j 1) + f (x + Pi.single j 1)) := by
        rw [hm]
        field_simp [hd_ne]
      linarith
    have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦
      add_le_add (hx₀ _) (hx₀ _))).mp hsum_eq.symm k (Finset.mem_univ k)
    linarith [hx₀ (x - Pi.single k 1), hx₀ (x + Pi.single k 1)]
  have hcoord_shift : ∀ {x : Fin d → ℤ}, f x = f x₀ → ∀ (k : Fin d) (c : ℤ),
      f (x + Pi.single k c) = f x₀ := by
    intro x hx k c
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
    · induction n with
      | zero => simpa using hx
      | succ m ih =>
        have h1 : x + Pi.single k ((m + 1 : ℕ) : ℤ) =
            (x + Pi.single k (m : ℤ)) + Pi.single k 1 := by
          ext j
          by_cases hjk : j = k <;> simp [hjk, add_assoc]
        rw [h1]
        exact hstep_pos ih k
    · induction n with
      | zero => simpa using hx
      | succ m ih =>
        have h1 : x + Pi.single k (-((m + 1 : ℕ) : ℤ)) =
            (x + Pi.single k (-(m : ℤ))) - Pi.single k 1 := by
          ext j
          by_cases hjk : j = k <;> simp [hjk, sub_eq_add_neg, add_assoc, add_comm]
        rw [h1]
        exact hstep_neg ih k
  have hconst : ∀ y : Fin d → ℤ, f y = f x₀ := by
    intro y
    suffices h : ∀ s : Finset (Fin d),
        f (x₀ + ∑ k ∈ s, Pi.single k (y k - x₀ k)) = f x₀ by
      have huniv : x₀ + ∑ k ∈ Finset.univ, Pi.single k (y k - x₀ k) = y := by
        ext j
        simp
      simpa [huniv] using h Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert k s' hks ih =>
      rw [Finset.sum_insert hks, ← add_assoc, add_right_comm]
      exact hcoord_shift ih k (y k - x₀ k)
  intro x y
  rw [hconst x, hconst y]

private theorem pos_lattice_harmonic_le_pow {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : HasLatticeMeanValue f) (hnonneg : ∀ x : Fin d → ℤ, 0 ≤ f x) (x : Fin d → ℤ) :
    f x ≤ (2 * (d : ℝ)) ^ (∑ k : Fin d, (x k).natAbs) * f 0 := by
  rcases hasLatticeMeanValue_def f |>.mp hf with ⟨hd, hmean⟩
  have hd_pos : 0 < 2 * (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  suffices h : ∀ n : ℕ, ∀ y : Fin d → ℤ, (∑ k : Fin d, (y k).natAbs) = n →
      f y ≤ (2 * (d : ℝ)) ^ n * f 0 from
    h (∑ k : Fin d, (x k).natAbs) x rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by
      ext k
      have hk := Finset.sum_eq_zero_iff.mp hy k (Finset.mem_univ k)
      exact Int.natAbs_eq_zero.mp hk
    subst hy0
    simp
  | succ m ih =>
    intro y hy
    have hex : ∃ k : Fin d, 0 < (y k).natAbs := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ k : Fin d, (y k).natAbs = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hall k)
      omega
    rcases hex with ⟨k, hk⟩
    rcases lt_trichotomy (y k) 0 with hneg | hzero | hpos
    · let z : Fin d → ℤ := y + Pi.single k 1
      have hz_sum : ∑ j : Fin d, (z j).natAbs = m := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (y j).natAbs)
          (Finset.mem_univ k)
        have hsplitz := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (z j).natAbs)
          (Finset.mem_univ k)
        have herase :
            ∑ j ∈ Finset.univ.erase k, (z j).natAbs =
              ∑ j ∈ Finset.univ.erase k, (y j).natAbs := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [z, hjk]
        have hzk : (z k).natAbs + 1 = (y k).natAbs := by
          dsimp [z]
          simp only [Pi.single_eq_same]
          omega
        omega
      have hy_sub : z - Pi.single k 1 = y := add_sub_cancel_right y _
      have hterm_le : f y ≤ ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1)) := by
        have hmem := Finset.single_le_sum (f := fun j : Fin d ↦ f (z - Pi.single j 1) +
          f (z + Pi.single j 1)) (fun j _ ↦ add_nonneg (hnonneg _) (hnonneg _))
          (Finset.mem_univ k)
        rw [hy_sub] at hmem
        linarith [hnonneg (z + Pi.single k 1)]
      have hmeanz := hmean z
      have hle2d : f y ≤ (2 * (d : ℝ)) * f z := by
        rw [hmeanz]
        have hcancel : (2 * (d : ℝ)) * ((1 / (2 * (d : ℝ))) *
            ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1))) =
            ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1)) := by
          field_simp [hd_pos.ne']
        linarith
      calc
        f y ≤ (2 * (d : ℝ)) * f z := hle2d
        _ ≤ (2 * (d : ℝ)) * ((2 * (d : ℝ)) ^ m * f 0) := by gcongr; exact ih z hz_sum
        _ = (2 * (d : ℝ)) ^ (m + 1) * f 0 := by ring
    · omega
    · let z : Fin d → ℤ := y - Pi.single k 1
      have hz_sum : ∑ j : Fin d, (z j).natAbs = m := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (y j).natAbs)
          (Finset.mem_univ k)
        have hsplitz := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (z j).natAbs)
          (Finset.mem_univ k)
        have herase :
            ∑ j ∈ Finset.univ.erase k, (z j).natAbs =
              ∑ j ∈ Finset.univ.erase k, (y j).natAbs := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [z, hjk]
        have hzk : (z k).natAbs + 1 = (y k).natAbs := by
          dsimp [z]
          simp only [Pi.single_eq_same]
          omega
        omega
      have hy_add : z + Pi.single k 1 = y := sub_add_cancel y _
      have hterm_le : f y ≤ ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1)) := by
        have hmem := Finset.single_le_sum (f := fun j : Fin d ↦ f (z - Pi.single j 1) +
          f (z + Pi.single j 1)) (fun j _ ↦ add_nonneg (hnonneg _) (hnonneg _))
          (Finset.mem_univ k)
        rw [hy_add] at hmem
        linarith [hnonneg (z - Pi.single k 1)]
      have hmeanz := hmean z
      have hle2d : f y ≤ (2 * (d : ℝ)) * f z := by
        rw [hmeanz]
        have hcancel : (2 * (d : ℝ)) * ((1 / (2 * (d : ℝ))) *
            ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1))) =
            ∑ j : Fin d, (f (z - Pi.single j 1) + f (z + Pi.single j 1)) := by
          field_simp [hd_pos.ne']
        linarith
      calc
        f y ≤ (2 * (d : ℝ)) * f z := hle2d
        _ ≤ (2 * (d : ℝ)) * ((2 * (d : ℝ)) ^ m * f 0) := by gcongr; exact ih z hz_sum
        _ = (2 * (d : ℝ)) ^ (m + 1) * f 0 := by ring

private theorem hasLatticeMeanValue_translate {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : HasLatticeMeanValue f) (y : Fin d → ℤ) :
    HasLatticeMeanValue (fun x : Fin d → ℤ ↦ f (x + y)) := by
  rcases hasLatticeMeanValue_def f |>.mp hf with ⟨hd, hmean⟩
  rw [hasLatticeMeanValue_def]
  refine ⟨hd, fun x ↦ ?_⟩
  rw [hmean (x + y)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : x - Pi.single k 1 + y = x + y - Pi.single k 1 := sub_add_eq_add_sub x _ y
  have h2 : x + Pi.single k 1 + y = x + y + Pi.single k 1 := add_right_comm x _ y
  rw [h1, h2]

private theorem hasLatticeMeanValue_of_tendsto {d : ℕ} {u : ℕ → (Fin d → ℤ) → ℝ}
    {f : (Fin d → ℤ) → ℝ} (hd : 1 ≤ d)
    (hu : ∀ n : ℕ, HasLatticeMeanValue (u n))
    (hlim : ∀ x : Fin d → ℤ, Filter.Tendsto (fun n ↦ u n x) Filter.atTop (nhds (f x))) :
    HasLatticeMeanValue f := by
  rw [hasLatticeMeanValue_def]
  refine ⟨hd, fun x ↦ ?_⟩
  have hsum_tend : ∀ s : Finset (Fin d),
      Filter.Tendsto
        (fun n ↦ ∑ k ∈ s, (u n (x - Pi.single k 1) + u n (x + Pi.single k 1)))
        Filter.atTop
        (nhds (∑ k ∈ s, (f (x - Pi.single k 1) + f (x + Pi.single k 1)))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert k s' hks ih =>
      simp only [Finset.sum_insert hks]
      exact ((hlim _).add (hlim _)).add ih
  have hrhs : Filter.Tendsto
      (fun n ↦ (1 / (2 * (d : ℝ))) *
        ∑ k : Fin d, (u n (x - Pi.single k 1) + u n (x + Pi.single k 1)))
      Filter.atTop
      (nhds ((1 / (2 * (d : ℝ))) *
        ∑ k : Fin d, (f (x - Pi.single k 1) + f (x + Pi.single k 1)))) :=
    (hsum_tend Finset.univ).const_mul _
  have heq :
      (fun n ↦ u n x) =
      (fun n ↦ (1 / (2 * (d : ℝ))) *
        ∑ k : Fin d, (u n (x - Pi.single k 1) + u n (x + Pi.single k 1))) := by
    ext n
    exact ((hasLatticeMeanValue_def (u n)).mp (hu n)).2 x
  have hlimx := hlim x
  rw [heq] at hlimx
  exact tendsto_nhds_unique hlimx hrhs

private theorem exists_partialExpLatticeHarmonic {d : ℕ} (hd : 1 ≤ d) :
    ∀ r : ℕ, r ≤ d → ∃ (β : Fin d → ℝ) (g : (Fin d → ℤ) → ℝ),
      IsPartialExpLatticeHarmonic r β g ∧
        ∀ k : Fin d, (k : ℕ) < r → ∀ h : (Fin d → ℤ) → ℝ,
          IsPartialExpLatticeHarmonic (k : ℕ) β h →
          ∀ x : Fin d → ℤ, h (x + Pi.single k 1) ≤ β k * h x := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 1, fun _ ↦ 1,
      ⟨hasLatticeMeanValue_const hd 1, fun _ ↦ zero_lt_one, rfl, ?_⟩, ?_⟩
    · intro k hk
      omega
    · intro k hk
      omega
  | succ m ih =>
    intro hmd
    obtain ⟨β₀, g₀, hg₀, hub₀⟩ := ih (by omega)
    let kₘ : Fin d := ⟨m, by omega⟩
    let S : Set ℝ :=
      {v : ℝ | ∃ h : (Fin d → ℤ) → ℝ, IsPartialExpLatticeHarmonic m β₀ h ∧ v = h (Pi.single kₘ 1)}
    have hS_ne : S.Nonempty := ⟨g₀ (Pi.single kₘ 1), g₀, hg₀, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨2 * (d : ℝ), ?_⟩
      rintro v ⟨h, hh, rfl⟩
      have hb := pos_lattice_harmonic_le_pow hh.1 (fun x ↦ (hh.2.1 x).le) (Pi.single kₘ 1)
      rw [hh.2.2.1, mul_one] at hb
      have hsum1 : ∑ j : Fin d, ((Pi.single kₘ (1 : ℤ) : Fin d → ℤ) j).natAbs = 1 := by
        rw [Finset.sum_eq_single kₘ]
        · simp
        · intro j _ hjk
          simp [hjk]
        · intro hmem
          exact absurd (Finset.mem_univ kₘ) hmem
      rwa [hsum1, pow_one] at hb
    set βₘ : ℝ := sSup S
    let β : Fin d → ℝ := Function.update β₀ kₘ βₘ
    have hub_m : ∀ h : (Fin d → ℤ) → ℝ, IsPartialExpLatticeHarmonic m β₀ h →
        ∀ x : Fin d → ℤ, h (x + Pi.single kₘ 1) ≤ βₘ * h x := by
      intro h hh x
      have hx_pos : 0 < h x := hh.2.1 x
      suffices hdiv : (h x)⁻¹ * h (x + Pi.single kₘ 1) ≤ βₘ by
        have hmul := mul_le_mul_of_nonneg_left hdiv hx_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_comm] at hmul
      let hx_shift : (Fin d → ℤ) → ℝ := (h x)⁻¹ • (fun y : Fin d → ℤ ↦ h (y + x))
      have hhx : IsPartialExpLatticeHarmonic m β₀ hx_shift := by
        refine ⟨(hasLatticeMeanValue_translate hh.1 x).smul (h x)⁻¹, fun y ↦ ?_, ?_, ?_⟩
        · simp only [hx_shift, Pi.smul_apply, smul_eq_mul]
          exact mul_pos (inv_pos.mpr hx_pos) (hh.2.1 _)
        · simp only [hx_shift, Pi.smul_apply, smul_eq_mul, zero_add]
          exact inv_mul_cancel₀ hx_pos.ne'
        · intro k hk y
          simp only [hx_shift, Pi.smul_apply, smul_eq_mul]
          have h1 : y + Pi.single k 1 + x = (y + x) + Pi.single k 1 := add_right_comm y _ x
          rw [h1, hh.2.2.2 k hk (y + x)]
          ring
      refine le_csSup hS_bdd ⟨hx_shift, hhx, ?_⟩
      simp only [hx_shift, Pi.smul_apply, smul_eq_mul]
      rw [add_comm (Pi.single kₘ 1) x]
    obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    have hu_ex : ∀ n : ℕ, ∃ h : (Fin d → ℤ) → ℝ,
        IsPartialExpLatticeHarmonic m β₀ h ∧ u n = h (Pi.single kₘ 1) := fun n ↦ hu_mem n
    choose h_seq hh_seq hu_eq using hu_ex
    let K : Set ((Fin d → ℤ) → ℝ) :=
      {h : (Fin d → ℤ) → ℝ |
        ∀ x : Fin d → ℤ, h x ∈ Set.Icc (0 : ℝ) ((2 * (d : ℝ)) ^ (∑ j : Fin d, (x j).natAbs))}
    have hK_compact : IsCompact K := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
    have hh_in_K : ∀ n : ℕ, h_seq n ∈ K := by
      intro n x
      refine ⟨(hh_seq n).2.1 x |>.le, ?_⟩
      have hb := pos_lattice_harmonic_le_pow (hh_seq n).1 (fun y ↦ (hh_seq n).2.1 y |>.le) x
      rwa [(hh_seq n).2.2.1, mul_one] at hb
    obtain ⟨f_ext, hf_ext_K, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hh_in_K
    have hlim_pt : ∀ x : Fin d → ℤ,
        Filter.Tendsto (fun n ↦ h_seq (φ n) x) Filter.atTop (nhds (f_ext x)) :=
      tendsto_pi_nhds.mp hφ_tend
    have hf_ext_harm : HasLatticeMeanValue f_ext :=
      hasLatticeMeanValue_of_tendsto hd (fun n ↦ (hh_seq (φ n)).1) hlim_pt
    have hf_ext_zero : f_ext 0 = 1 := by
      have hconst : (fun n ↦ h_seq (φ n) 0) = fun _ ↦ 1 := by
        ext n
        exact (hh_seq (φ n)).2.2.1
      have hlim0 := hlim_pt 0
      rw [hconst] at hlim0
      exact tendsto_nhds_unique hlim0 tendsto_const_nhds
    have hf_ext_pos : ∀ x : Fin d → ℤ, 0 < f_ext x := by
      intro x
      by_contra hle
      push Not at hle
      have hx0 : f_ext x = 0 := le_antisymm hle (hf_ext_K x).1
      have h0x := lattice_min_principle hf_ext_harm ⟨x, fun y ↦ hx0 ▸ (hf_ext_K y).1⟩ 0 x
      linarith
    have hf_ext_prev : ∀ k : Fin d, (k : ℕ) < m →
        ∀ x : Fin d → ℤ, f_ext (x + Pi.single k 1) = β₀ k * f_ext x := by
      intro k hk x
      have hconst : (fun n ↦ h_seq (φ n) (x + Pi.single k 1)) =
          fun n ↦ β₀ k * h_seq (φ n) x := by
        ext n
        exact (hh_seq (φ n)).2.2.2 k hk x
      have hlim1 := hlim_pt (x + Pi.single k 1)
      rw [hconst] at hlim1
      exact tendsto_nhds_unique hlim1 ((hlim_pt x).const_mul (β₀ k))
    have hf_ext_part_m : IsPartialExpLatticeHarmonic m β₀ f_ext :=
      ⟨hf_ext_harm, hf_ext_pos, hf_ext_zero, hf_ext_prev⟩
    have hf_ext_km0 : f_ext (Pi.single kₘ 1) = βₘ := by
      have hlim1 :
          Filter.Tendsto (fun n ↦ h_seq (φ n) (Pi.single kₘ 1)) Filter.atTop (nhds βₘ) := by
        have heq : (fun n ↦ h_seq (φ n) (Pi.single kₘ 1)) = u ∘ φ := by
          ext n
          exact (hu_eq (φ n)).symm
        rw [heq]
        exact hu_tend.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique (hlim_pt (Pi.single kₘ 1)) hlim1
    have hprop_step : ∀ {x : Fin d → ℤ},
        f_ext (x + Pi.single kₘ 1) = βₘ * f_ext x →
        ∀ j : Fin d,
          f_ext (x + Pi.single kₘ 1 - Pi.single j 1) = βₘ * f_ext (x - Pi.single j 1) ∧
          f_ext (x + Pi.single kₘ 1 + Pi.single j 1) = βₘ * f_ext (x + Pi.single j 1) := by
      intro x hx
      have hm1 := ((hasLatticeMeanValue_def f_ext).mp hf_ext_harm).2 (x + Pi.single kₘ 1)
      have hm0 := ((hasLatticeMeanValue_def f_ext).mp hf_ext_harm).2 x
      have hd_ne : (2 * (d : ℝ)) ≠ 0 := by
        have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        positivity
      have hsum_eq :
          ∑ j ∈ Finset.univ,
            (f_ext (x + Pi.single kₘ 1 - Pi.single j 1) +
              f_ext (x + Pi.single kₘ 1 + Pi.single j 1)) =
          ∑ j ∈ Finset.univ,
            (βₘ * f_ext (x - Pi.single j 1) + βₘ * f_ext (x + Pi.single j 1)) := by
        have hs1 : 2 * (d : ℝ) * f_ext (x + Pi.single kₘ 1) =
            ∑ j : Fin d, (f_ext (x + Pi.single kₘ 1 - Pi.single j 1) +
              f_ext (x + Pi.single kₘ 1 + Pi.single j 1)) := by
          rw [hm1]
          field_simp [hd_ne]
        have hs0 : 2 * (d : ℝ) * f_ext x =
            ∑ j : Fin d, (f_ext (x - Pi.single j 1) + f_ext (x + Pi.single j 1)) := by
          rw [hm0]
          field_simp [hd_ne]
        rw [← hs1, hx]
        calc
          2 * (d : ℝ) * (βₘ * f_ext x) = βₘ * (2 * (d : ℝ) * f_ext x) := by ring
          _ = ∑ j : Fin d, (βₘ * f_ext (x - Pi.single j 1) + βₘ * f_ext (x + Pi.single j 1)) := by
            rw [hs0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      have hle : ∀ j ∈ Finset.univ,
          f_ext (x + Pi.single kₘ 1 - Pi.single j 1) +
            f_ext (x + Pi.single kₘ 1 + Pi.single j 1) ≤
          βₘ * f_ext (x - Pi.single j 1) + βₘ * f_ext (x + Pi.single j 1) := by
        intro j _
        have h1 : x + Pi.single kₘ 1 - Pi.single j 1 = (x - Pi.single j 1) + Pi.single kₘ 1 :=
          add_sub_right_comm x _ _
        have h2 : x + Pi.single kₘ 1 + Pi.single j 1 = (x + Pi.single j 1) + Pi.single kₘ 1 :=
          add_right_comm x _ _
        refine add_le_add ?_ ?_
        · rw [h1]
          exact hub_m f_ext hf_ext_part_m (x - Pi.single j 1)
        · rw [h2]
          exact hub_m f_ext hf_ext_part_m (x + Pi.single j 1)
      have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
      intro j
      have hj := hall j (Finset.mem_univ j)
      have h1 : x + Pi.single kₘ 1 - Pi.single j 1 = (x - Pi.single j 1) + Pi.single kₘ 1 :=
        add_sub_right_comm x _ _
      have h2 : x + Pi.single kₘ 1 + Pi.single j 1 = (x + Pi.single j 1) + Pi.single kₘ 1 :=
        add_right_comm x _ _
      have hb1 : f_ext (x + Pi.single kₘ 1 - Pi.single j 1) ≤ βₘ * f_ext (x - Pi.single j 1) := by
        rw [h1]
        exact hub_m f_ext hf_ext_part_m (x - Pi.single j 1)
      have hb2 : f_ext (x + Pi.single kₘ 1 + Pi.single j 1) ≤ βₘ * f_ext (x + Pi.single j 1) := by
        rw [h2]
        exact hub_m f_ext hf_ext_part_m (x + Pi.single j 1)
      exact ⟨by linarith, by linarith⟩
    have hf_ext_km : ∀ x : Fin d → ℤ, f_ext (x + Pi.single kₘ 1) = βₘ * f_ext x := by
      have h0 : f_ext ((0 : Fin d → ℤ) + Pi.single kₘ 1) = βₘ * f_ext 0 := by
        rw [zero_add, hf_ext_zero, mul_one]
        exact hf_ext_km0
      have hcoord : ∀ {x : Fin d → ℤ}, f_ext (x + Pi.single kₘ 1) = βₘ * f_ext x →
          ∀ (j : Fin d) (c : ℤ),
            f_ext ((x + Pi.single j c) + Pi.single kₘ 1) = βₘ * f_ext (x + Pi.single j c) := by
        intro x hx j c
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
        · induction n with
          | zero => simpa using hx
          | succ s ihs =>
            have h1 : x + Pi.single j ((s + 1 : ℕ) : ℤ) =
                (x + Pi.single j (s : ℤ)) + Pi.single j 1 := by
              ext i
              by_cases hij : i = j <;> simp [hij, add_assoc]
            rw [h1, add_right_comm]
            exact (hprop_step ihs j).2
        · induction n with
          | zero => simpa using hx
          | succ s ihs =>
            have h1 : x + Pi.single j (-((s + 1 : ℕ) : ℤ)) =
                (x + Pi.single j (-(s : ℤ))) - Pi.single j 1 := by
              ext i
              by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_assoc, add_comm]
            rw [h1, sub_add_eq_add_sub]
            exact (hprop_step ihs j).1
      intro x
      suffices h : ∀ s : Finset (Fin d),
          let y := (0 : Fin d → ℤ) + ∑ j ∈ s, Pi.single j (x j)
          f_ext (y + Pi.single kₘ 1) = βₘ * f_ext y by
        have huniv : (0 : Fin d → ℤ) + ∑ j ∈ Finset.univ, Pi.single j (x j) = x := by
          ext i
          simp
        simpa [huniv] using h Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simpa using h0
      | @insert j s' hjs ih =>
        dsimp only
        have hsum_ins :
            (0 : Fin d → ℤ) + ∑ i ∈ insert j s', Pi.single i (x i) =
              ((0 : Fin d → ℤ) + ∑ i ∈ s', Pi.single i (x i)) + Pi.single j (x j) := by
          ext i
          by_cases hi : i = j <;> simp [hjs, hi, add_comm]
        rw [hsum_ins]
        exact hcoord ih j (x j)
    have hprev_eq : ∀ k : Fin d, (k : ℕ) < m → β k = β₀ k := by
      intro k hk
      have hne : k ≠ kₘ := by
        intro heq
        have : (k : ℕ) = m := congrArg Fin.val heq
        omega
      simp [β, hne]
    refine ⟨β, f_ext, ⟨hf_ext_harm, hf_ext_pos, hf_ext_zero, ?_⟩, ?_⟩
    · intro k hk x
      by_cases hkm : (k : ℕ) = m
      · have hkeq : k = kₘ := Fin.ext hkm
        subst hkeq
        simp only [β, Function.update_self]
        exact hf_ext_km x
      · rw [hprev_eq k (by omega)]
        exact hf_ext_prev k (by omega) x
    · intro k hk h hh x
      by_cases hkm : (k : ℕ) = m
      · have hkeq : k = kₘ := Fin.ext hkm
        subst hkeq
        simp only [β, Function.update_self]
        have hh_m : IsPartialExpLatticeHarmonic m β₀ h := by
          refine ⟨hh.1, hh.2.1, hh.2.2.1, fun j hj y ↦ ?_⟩
          rw [← hprev_eq j hj]
          exact hh.2.2.2 j hj y
        exact hub_m h hh_m x
      · rw [hprev_eq k (by omega)]
        refine hub₀ k (by omega) h ?_ x
        refine ⟨hh.1, hh.2.1, hh.2.2.1, fun j hj y ↦ ?_⟩
        rw [← hprev_eq j (by omega)]
        exact hh.2.2.2 j hj y

/-- Higher-dimensional discrete Liouville theorem: for any `1 ≤ d`, every nonnegative function on
`Fin d → ℤ` satisfying the `2 d`-neighbor lattice mean value property is constant. -/
theorem nonneg_lattice_harmonic_const {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : HasLatticeMeanValue f) (hnonneg : ∀ x : Fin d → ℤ, 0 ≤ f x) :
    ∀ x y : Fin d → ℤ, f x = f y := by
  rcases hasLatticeMeanValue_def f |>.mp hf with ⟨hd, hmean⟩
  by_cases hf0 : f 0 = 0
  · exact lattice_min_principle hf ⟨0, fun x ↦ hf0 ▸ hnonneg x⟩
  · have hpos : ∀ x : Fin d → ℤ, 0 < f x := by
      intro x
      by_contra hle
      push Not at hle
      have hx0 : f x = 0 := le_antisymm hle (hnonneg x)
      have h0x := lattice_min_principle hf ⟨x, fun y ↦ hx0 ▸ hnonneg y⟩ 0 x
      exact hf0 (h0x.trans hx0)
    obtain ⟨β, g, hg, hub⟩ := exists_partialExpLatticeHarmonic hd d le_rfl
    have hβ_pos : ∀ k : Fin d, 0 < β k := by
      intro k
      have hk := hg.2.2.2 k k.2 0
      rw [zero_add, hg.2.2.1, mul_one] at hk
      rw [← hk]
      exact hg.2.1 (Pi.single k 1)
    have hβ_inv : ∀ k : Fin d, g (-Pi.single k 1) = (β k)⁻¹ := by
      intro k
      have hk := hg.2.2.2 k k.2 (-Pi.single k 1)
      rw [neg_add_cancel, hg.2.2.1] at hk
      exact eq_inv_of_mul_eq_one_right hk.symm
    have hg_mean0 := ((hasLatticeMeanValue_def g).mp hg.1).2 0
    rw [hg.2.2.1] at hg_mean0
    have hd_ne : (2 * (d : ℝ)) ≠ 0 := by
      have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      positivity
    have hsum_beta : ∑ k : Fin d, ((β k)⁻¹ + β k) = 2 * (d : ℝ) := by
      have hmul : 2 * (d : ℝ) * 1 =
          ∑ k : Fin d, (g ((0 : Fin d → ℤ) - Pi.single k 1) +
            g ((0 : Fin d → ℤ) + Pi.single k 1)) := by
        rw [hg_mean0]
        field_simp [hd_ne]
      simp only [zero_sub, zero_add] at hmul
      have hrewrite :
          ∑ k : Fin d, (g (-Pi.single k 1) + g (Pi.single k 1)) =
            ∑ k : Fin d, ((β k)⁻¹ + β k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := hg.2.2.2 k k.2 0
        rw [zero_add, hg.2.2.1, mul_one] at hk
        rw [hβ_inv k, hk]
      linarith
    have hsum_two : ∑ _k : Fin d, (2 : ℝ) = 2 * (d : ℝ) := by
      simp [mul_comm]
    have hβ_one : ∀ k : Fin d, β k = 1 := by
      have hall := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦
        by linarith [two_le_add_inv (hβ_pos k)])).mp (hsum_two.trans hsum_beta.symm)
      intro k
      have hk := hall k (Finset.mem_univ k)
      have hsq : (β k - 1) ^ 2 = 0 := by
        have hmul : ((β k)⁻¹ + β k) * β k = 2 * β k := by rw [← hk]
        rw [add_mul, inv_mul_cancel₀ (hβ_pos k).ne'] at hmul
        linarith [show (β k - 1) ^ 2 = (β k) ^ 2 - 2 * β k + 1 by ring,
          show β k * β k = (β k) ^ 2 by ring]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let reflCoord : Fin d → (Fin d → ℤ) → (Fin d → ℤ) :=
      fun k u i ↦ if i = k then -u i else u i
    have hrefl_invol : ∀ (k : Fin d) (u : Fin d → ℤ), reflCoord k (reflCoord k u) = u := by
      intro k u
      ext i
      by_cases hik : i = k <;> simp [reflCoord, hik]
    have hrefl_zero : ∀ k : Fin d, reflCoord k 0 = 0 := by
      intro k
      ext i
      simp [reflCoord]
    have hrefl_harmonic : ∀ {h : (Fin d → ℤ) → ℝ}, HasLatticeMeanValue h →
        ∀ k : Fin d, HasLatticeMeanValue (fun u ↦ h (reflCoord k u)) := by
      intro h hh k
      rcases hasLatticeMeanValue_def h |>.mp hh with ⟨hd', hm'⟩
      rw [hasLatticeMeanValue_def]
      refine ⟨hd', fun u ↦ ?_⟩
      rw [hm' (reflCoord k u)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        have h1 : reflCoord j (u - Pi.single j 1) = reflCoord j u + Pi.single j 1 := by
          ext i
          by_cases hij : i = j <;> simp [reflCoord, hij, sub_eq_add_neg, add_comm]
        have h2 : reflCoord j (u + Pi.single j 1) = reflCoord j u - Pi.single j 1 := by
          ext i
          by_cases hij : i = j <;> simp [reflCoord, hij, sub_eq_add_neg, add_comm]
        rw [h1, h2, add_comm]
      · have h1 : reflCoord k (u - Pi.single j 1) = reflCoord k u - Pi.single j 1 := by
          ext i
          by_cases hik : i = k
          · subst hik
            simp [reflCoord, Ne.symm hjk]
          · by_cases hij : i = j <;> simp [reflCoord, hik, hij, hjk]
        have h2 : reflCoord k (u + Pi.single j 1) = reflCoord k u + Pi.single j 1 := by
          ext i
          by_cases hik : i = k
          · subst hik
            simp [reflCoord, Ne.symm hjk]
          · by_cases hij : i = j <;> simp [reflCoord, hik, hij, hjk]
        rw [h1, h2]
    let fn : (Fin d → ℤ) → ℝ := (f 0)⁻¹ • f
    have hfn_harm : HasLatticeMeanValue fn := hf.smul (f 0)⁻¹
    have hfn_pos : ∀ z : Fin d → ℤ, 0 < fn z := fun z ↦ mul_pos (inv_pos.mpr (hpos 0)) (hpos z)
    have hfn_0 : fn 0 = 1 := inv_mul_cancel₀ (hpos 0).ne'
    have hstep_le_m : ∀ m : ℕ, m ≤ d →
        ∀ k : Fin d, (k : ℕ) < m → ∀ z : Fin d → ℤ, fn (z + Pi.single k 1) = fn z := by
      intro m
      induction m with
      | zero =>
        intro _ k hk
        omega
      | succ s ih =>
        intro hsd k hk
        by_cases hks : (k : ℕ) < s
        · exact ih (by omega) k hks
        · have hks_eq : (k : ℕ) = s := by omega
          let kₛ : Fin d := ⟨s, by omega⟩
          have hkeq : k = kₛ := Fin.ext hks_eq
          rw [hkeq]
          have hpart : IsPartialExpLatticeHarmonic s β fn := by
            refine ⟨hfn_harm, hfn_pos, hfn_0, fun j hj z ↦ ?_⟩
            rw [hβ_one j, one_mul]
            exact ih (by omega) j hj z
          have hpart_refl :
              IsPartialExpLatticeHarmonic s β (fun u ↦ fn (reflCoord kₛ u)) := by
            refine ⟨hrefl_harmonic hfn_harm kₛ, fun u ↦ hfn_pos _, ?_, fun j hj z ↦ ?_⟩
            · dsimp only
              rw [hrefl_zero, hfn_0]
            · have hjk : j ≠ kₛ := by
                intro heq
                have : (j : ℕ) = s := congrArg Fin.val heq
                omega
              have hshift : reflCoord kₛ (z + Pi.single j 1) =
                  reflCoord kₛ z + Pi.single j 1 := by
                ext i
                by_cases his : i = kₛ
                · subst his
                  simp [reflCoord, Ne.symm hjk]
                · by_cases hij : i = j <;> simp [reflCoord, his, hij, hjk]
              dsimp only
              rw [hshift, hβ_one j, one_mul]
              exact ih (by omega) j hj _
          intro z
          have hpos_le : fn (z + Pi.single kₛ 1) ≤ fn z := by
            simpa [hβ_one kₛ] using hub kₛ (by omega) fn hpart z
          have hneg_le : fn z ≤ fn (z + Pi.single kₛ 1) := by
            have hubr := hub kₛ (by omega)
              (fun u ↦ fn (reflCoord kₛ u)) hpart_refl
              (reflCoord kₛ (z + Pi.single kₛ 1))
            rw [hβ_one kₛ, one_mul, hrefl_invol] at hubr
            have hback : reflCoord kₛ
                (reflCoord kₛ (z + Pi.single kₛ 1) + Pi.single kₛ 1) = z := by
              ext i
              by_cases his : i = kₛ
              · subst his
                simp [reflCoord]
              · simp [reflCoord, his]
            rwa [hback] at hubr
          exact le_antisymm hpos_le hneg_le
    have hstep_eq : ∀ (k : Fin d) (z : Fin d → ℤ), fn (z + Pi.single k 1) = fn z :=
      fun k z ↦ hstep_le_m d le_rfl k k.2 z
    have hstep_sub_eq : ∀ (k : Fin d) (z : Fin d → ℤ), fn (z - Pi.single k 1) = fn z := by
      intro k z
      exact (hstep_eq k (z - Pi.single k 1)).symm.trans (congrArg fn (sub_add_cancel z _))
    have hcoord_eq : ∀ (k : Fin d) (c : ℤ) (z : Fin d → ℤ), fn (z + Pi.single k c) = fn z := by
      intro k c z
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
      · induction n with
        | zero => simp
        | succ m ih =>
          have h1 : z + Pi.single k ((m + 1 : ℕ) : ℤ) =
              (z + Pi.single k (m : ℤ)) + Pi.single k 1 := by
            ext i
            by_cases hik : i = k <;> simp [hik, add_assoc]
          rw [h1, hstep_eq, ih]
      · induction n with
        | zero => simp
        | succ m ih =>
          have h1 : z + Pi.single k (-((m + 1 : ℕ) : ℤ)) =
              (z + Pi.single k (-(m : ℤ))) - Pi.single k 1 := by
            ext i
            by_cases hik : i = k <;> simp [hik, sub_eq_add_neg, add_assoc, add_comm]
          rw [h1, hstep_sub_eq, ih]
    have hfn_const : ∀ z : Fin d → ℤ, fn z = fn 0 := by
      intro z
      suffices h : ∀ s : Finset (Fin d),
          fn ((0 : Fin d → ℤ) + ∑ k ∈ s, Pi.single k (z k)) = fn 0 by
        have huniv : (0 : Fin d → ℤ) + ∑ k ∈ Finset.univ, Pi.single k (z k) = z := by
          ext i
          simp
        simpa [huniv] using h Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert k s' hks ih =>
        rw [Finset.sum_insert hks, ← add_assoc, add_right_comm]
        rw [hcoord_eq, ih]
    intro x y
    have hfxy : fn x = fn y := (hfn_const x).trans (hfn_const y).symm
    dsimp [fn] at hfxy
    exact mul_left_cancel₀ (inv_ne_zero (hpos 0).ne') hfxy

end Papers.arxiv_2502_17471
