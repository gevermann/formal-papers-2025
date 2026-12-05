module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Manuilov (V. Manuilov), "Inverse semigroup of metrics on a double is fundamental",
arXiv:2512.14918v1 (2025), https://arxiv.org/abs/2512.14918v1. Original paper copyright (c) 2025
Vladimir Manuilov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Homeomorphisms of the Nonnegative Half-Line `[0, ∞)`

Monotonicity, zero-fixing, algebraic constructors, and piecewise-linear interpolation for
self-homeomorphisms of `[0, ∞)` (`Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)`), used in coarse equivalence
of metrics on a double and in the function-space order criterion (`arXiv:2512.14918v1`).

## Main declarations

- `HalfLineHomeomorph.strictMono_of_iciZero`, `HalfLineHomeomorph.apply_zero_of_iciZero`: strict
  monotonicity and zero-fixing on `Set.Ici (0 : ℝ)`.
- `HalfLineHomeomorph.iciZero_symm_le_iff`, `HalfLineHomeomorph.coe_iciZero_symm_le_iff`,
  `HalfLineHomeomorph.coe_iciZero_le_symm_iff`, `HalfLineHomeomorph.monotone_coe_of_iciZero`,
  `HalfLineHomeomorph.strictMono_coe_of_iciZero`: order characterizations and real-coerced
  monotonicity on `Set.Ici (0 : ℝ)`.
- `HalfLineHomeomorph.scaleIciZero`: positive scalar multiplication on `Set.Ici (0 : ℝ)`.
- `HalfLineHomeomorph.addIciZero`: pointwise sum of two self-homeomorphisms of `Set.Ici (0 : ℝ)`.
- `HalfLineHomeomorph.piecewiseLinearIciZero`: piecewise-linear self-homeomorphism interpolating an
  increasing unbounded sequence `a : ℕ → ℝ` with `a 0 = 0`.
- `HalfLineHomeomorph.exists_iciZero_nat_succ_lt`: constructs a self-homeomorphism `φ` with
  `φ (n + 1) < b n` for any positive sequence `b : ℕ → ℝ` tending to `∞`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14918

open Filter Set Topology
open scoped NNReal

namespace HalfLineHomeomorph

section IciZeroProperties

private def nnrealEquivIciZero : ℝ≥0 ≃ₜ Set.Ici (0 : ℝ) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := NNReal.continuous_coe.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Every self-homeomorphism of `Set.Ici (0 : ℝ)` is strictly monotone. -/
theorem strictMono_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) : StrictMono φ := by
  let ψ : ℝ≥0 ≃ₜ ℝ≥0 := (nnrealEquivIciZero.trans φ).trans nnrealEquivIciZero.symm
  have hψ : StrictMono ψ ∨ StrictAnti ψ := ψ.continuous.strictMono_of_inj ψ.injective
  rcases hψ with hm | ha
  · intro x y hxy
    exact hm (show (⟨x.1, x.2⟩ : ℝ≥0) < ⟨y.1, y.2⟩ from hxy)
  · exfalso
    obtain ⟨x, hx⟩ := φ.surjective ⟨(φ ⟨0, le_rfl⟩ : ℝ) + 1,
      Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp (φ ⟨0, le_rfl⟩).2])⟩
    have hx0 : (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) ≤ x := x.2
    rcases eq_or_lt_of_le hx0 with h0 | hlt
    · have hv := congrArg Subtype.val hx
      rw [← h0] at hv
      linarith
    · have hlt_nn : (⟨0, le_rfl⟩ : ℝ≥0) < ⟨x.1, x.2⟩ := hlt
      have hψlt := ha hlt_nn
      change (φ x : ℝ) < (φ ⟨0, le_rfl⟩ : ℝ) at hψlt
      have hv := congrArg Subtype.val hx
      linarith

/-- Every self-homeomorphism of `Set.Ici (0 : ℝ)` fixes `0`. -/
theorem apply_zero_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    φ ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
  have hm := strictMono_of_iciZero φ
  obtain ⟨x, hx⟩ := φ.surjective ⟨0, le_rfl⟩
  have hle : φ ⟨0, le_rfl⟩ ≤ φ x := hm.monotone x.2
  rw [hx] at hle
  exact le_antisymm hle (φ ⟨0, le_rfl⟩).2

/-- Monotonicity of a self-homeomorphism of `Set.Ici (0 : ℝ)`. -/
theorem monotone_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) : Monotone φ :=
  (strictMono_of_iciZero φ).monotone

/-- Order equivalence characterization `φ.symm x ≤ y ↔ x ≤ φ y` on `Set.Ici (0 : ℝ)`. -/
theorem iciZero_symm_le_iff (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : Set.Ici (0 : ℝ)} : φ.symm x ≤ y ↔ x ≤ φ y := by
  have hm := strictMono_of_iciZero φ
  simpa only [Homeomorph.apply_symm_apply] using (hm.le_iff_le (a := φ.symm x) (b := y)).symm

/-- Order equivalence characterization `x ≤ φ.symm y ↔ φ x ≤ y` on `Set.Ici (0 : ℝ)`. -/
theorem iciZero_le_symm_iff (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : Set.Ici (0 : ℝ)} : x ≤ φ.symm y ↔ φ x ≤ y := by
  have hm := strictMono_of_iciZero φ
  simpa only [Homeomorph.apply_symm_apply] using (hm.le_iff_le (a := x) (b := φ.symm y)).symm

/-- Real-coerced order equivalence `(φ.symm ⟨x, hx⟩ : ℝ) ≤ y ↔ x ≤ (φ ⟨y, hy⟩ : ℝ)`. -/
theorem coe_iciZero_symm_le_iff (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : ℝ} {hx : x ∈ Set.Ici (0 : ℝ)} {hy : y ∈ Set.Ici (0 : ℝ)} :
    (φ.symm ⟨x, hx⟩ : ℝ) ≤ y ↔ x ≤ (φ ⟨y, hy⟩ : ℝ) := by
  have h1 : (φ.symm ⟨x, hx⟩ : ℝ) ≤ y ↔ φ.symm ⟨x, hx⟩ ≤ (⟨y, hy⟩ : Set.Ici (0 : ℝ)) :=
    Subtype.coe_le_coe (x := φ.symm ⟨x, hx⟩) (y := ⟨y, hy⟩)
  have h2 : x ≤ (φ ⟨y, hy⟩ : ℝ) ↔ (⟨x, hx⟩ : Set.Ici (0 : ℝ)) ≤ φ ⟨y, hy⟩ :=
    Subtype.coe_le_coe (x := ⟨x, hx⟩) (y := φ ⟨y, hy⟩)
  exact h1.trans ((iciZero_symm_le_iff φ).trans h2.symm)

/-- Real-coerced order equivalence `x ≤ (φ.symm ⟨y, hy⟩ : ℝ) ↔ (φ ⟨x, hx⟩ : ℝ) ≤ y`. -/
theorem coe_iciZero_le_symm_iff (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : ℝ} {hx : x ∈ Set.Ici (0 : ℝ)} {hy : y ∈ Set.Ici (0 : ℝ)} :
    x ≤ (φ.symm ⟨y, hy⟩ : ℝ) ↔ (φ ⟨x, hx⟩ : ℝ) ≤ y := by
  have h1 : x ≤ (φ.symm ⟨y, hy⟩ : ℝ) ↔ (⟨x, hx⟩ : Set.Ici (0 : ℝ)) ≤ φ.symm ⟨y, hy⟩ :=
    Subtype.coe_le_coe (x := ⟨x, hx⟩) (y := φ.symm ⟨y, hy⟩)
  have h2 : (φ ⟨x, hx⟩ : ℝ) ≤ y ↔ φ ⟨x, hx⟩ ≤ (⟨y, hy⟩ : Set.Ici (0 : ℝ)) :=
    Subtype.coe_le_coe (x := φ ⟨x, hx⟩) (y := ⟨y, hy⟩)
  exact h1.trans ((iciZero_le_symm_iff φ).trans h2.symm)

/-- Real-coerced monotonicity of a self-homeomorphism of `Set.Ici (0 : ℝ)`. -/
theorem monotone_coe_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ)) (hxy : x ≤ y) :
    (φ ⟨x, hx⟩ : ℝ) ≤ (φ ⟨y, hy⟩ : ℝ) := by
  have hsub : (⟨x, hx⟩ : Set.Ici (0 : ℝ)) ≤ ⟨y, hy⟩ := Subtype.coe_le_coe.mp hxy
  exact Subtype.coe_le_coe.mpr (monotone_of_iciZero φ hsub)

/-- Real-coerced strict monotonicity of a self-homeomorphism of `Set.Ici (0 : ℝ)`. -/
theorem strictMono_coe_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    {x y : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ)) (hxy : x < y) :
    (φ ⟨x, hx⟩ : ℝ) < (φ ⟨y, hy⟩ : ℝ) := by
  have hsub : (⟨x, hx⟩ : Set.Ici (0 : ℝ)) < ⟨y, hy⟩ := Subtype.coe_lt_coe.mp hxy
  exact Subtype.coe_lt_coe.mpr (strictMono_of_iciZero φ hsub)

/-- Every self-homeomorphism of `Set.Ici (0 : ℝ)` tends to `+∞` as its argument tends to `+∞`. -/
theorem tendsto_coe_atTop_of_iciZero (φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    Tendsto (fun x : Set.Ici (0 : ℝ) ↦ (φ x : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨x, hx⟩ := φ.surjective ⟨max B 0, le_max_right B 0⟩
  refine ⟨x, fun y hy ↦ ?_⟩
  have hle : φ x ≤ φ y := monotone_of_iciZero φ hy
  rw [hx] at hle
  exact (le_max_left B 0).trans hle

end IciZeroProperties

section IciZeroConstructors

/-- Positive scalar dilation `t ↦ c * t` as a self-homeomorphism of `Set.Ici (0 : ℝ)`. -/
noncomputable def scaleIciZero {c : ℝ} (hc : 0 < c) :
    Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) where
  toFun t := ⟨c * t.1, mul_nonneg hc.le t.2⟩
  invFun t := ⟨c⁻¹ * t.1, mul_nonneg (inv_nonneg.mpr hc.le) t.2⟩
  left_inv t := Subtype.ext (by field_simp)
  right_inv t := Subtype.ext (by field_simp)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

@[simp, grind =] lemma coe_scaleIciZero {c : ℝ} (hc : 0 < c) (t : Set.Ici (0 : ℝ)) :
    (scaleIciZero hc t : ℝ) = c * t.1 := rfl

@[simp, grind =] lemma coe_scaleIciZero_symm {c : ℝ} (hc : 0 < c) (t : Set.Ici (0 : ℝ)) :
    ((scaleIciZero hc).symm t : ℝ) = c⁻¹ * t.1 := rfl

private lemma iciZero_add_surjective (φ ψ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    Function.Surjective (fun t : Set.Ici (0 : ℝ) ↦
      (⟨(φ t : ℝ) + (ψ t : ℝ), add_nonneg (φ t).2 (ψ t).2⟩ : Set.Ici (0 : ℝ))) := by
  intro ⟨y, hy⟩
  let g : ℝ → ℝ := fun t ↦
    (φ ⟨max t 0, le_max_right t 0⟩ : ℝ) + (ψ ⟨max t 0, le_max_right t 0⟩ : ℝ)
  have hcont : Continuous g := by
    have hmap : Continuous (fun t : ℝ ↦ (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ))) :=
      (continuous_id.max continuous_const).subtype_mk _
    exact (continuous_subtype_val.comp (φ.continuous.comp hmap)).add
      (continuous_subtype_val.comp (ψ.continuous.comp hmap))
  have h0 : g 0 = 0 := by
    change (φ ⟨max (0 : ℝ) 0, le_max_right _ _⟩ : ℝ) +
      (ψ ⟨max (0 : ℝ) 0, le_max_right _ _⟩ : ℝ) = 0
    have hz : (⟨max (0 : ℝ) 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ)) = ⟨0, le_rfl⟩ :=
      Subtype.ext (max_self 0)
    rw [hz, apply_zero_of_iciZero, apply_zero_of_iciZero]
    norm_num
  have htop : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨⟨b1, _⟩, h1⟩ := tendsto_atTop_atTop.mp (tendsto_coe_atTop_of_iciZero φ) (max B 0)
    obtain ⟨⟨b2, _⟩, _⟩ := tendsto_atTop_atTop.mp (tendsto_coe_atTop_of_iciZero ψ) 0
    refine ⟨max b1 b2, fun t ht ↦ ?_⟩
    have h1' : max B 0 ≤ (φ ⟨max t 0, le_max_right t 0⟩ : ℝ) :=
      h1 ⟨max t 0, le_max_right t 0⟩ ((le_max_left b1 b2).trans ht |>.trans (le_max_left t 0))
    have h2' : 0 ≤ (ψ ⟨max t 0, le_max_right t 0⟩ : ℝ) := (ψ _).2
    change B ≤ (φ ⟨max t 0, le_max_right t 0⟩ : ℝ) + (ψ ⟨max t 0, le_max_right t 0⟩ : ℝ)
    linarith [le_max_left B 0]
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp htop y
  have hM' : y ≤ g (max M 0) := hM (max M 0) (le_max_left M 0)
  have him : y ∈ g '' Set.Icc 0 (max M 0) :=
    intermediate_value_Icc (le_max_right M 0) hcont.continuousOn ⟨h0.le.trans hy, hM'⟩
  obtain ⟨t, ht, hteq⟩ := him
  refine ⟨⟨t, ht.1⟩, Subtype.ext ?_⟩
  change (φ ⟨t, ht.1⟩ : ℝ) + (ψ ⟨t, ht.1⟩ : ℝ) = y
  have hmax : (⟨max t 0, le_max_right t 0⟩ : Set.Ici (0 : ℝ)) = ⟨t, ht.1⟩ :=
    Subtype.ext (max_eq_left ht.1)
  simpa only [g, hmax] using hteq

/-- Pointwise sum `t ↦ φ t + ψ t` as a self-homeomorphism of `Set.Ici (0 : ℝ)`. -/
noncomputable def addIciZero (φ ψ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ)) :
    Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) :=
  let f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun t ↦
    ⟨(φ t : ℝ) + (ψ t : ℝ), add_nonneg (φ t).2 (ψ t).2⟩
  have hf_strict : StrictMono f := fun _ _ hab ↦
    add_lt_add (strictMono_of_iciZero φ hab) (strictMono_of_iciZero ψ hab)
  have hf_surj : Function.Surjective f := by
    exact iciZero_add_surjective φ ψ
  (hf_strict.orderIsoOfSurjective f hf_surj).toHomeomorph

@[simp, grind =] lemma coe_addIciZero (φ ψ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ))
    (t : Set.Ici (0 : ℝ)) : (addIciZero φ ψ t : ℝ) = (φ t : ℝ) + (ψ t : ℝ) := rfl

end IciZeroConstructors

section PiecewiseLinear

/-- Auxiliary piecewise-linear interpolation of `a : ℕ → ℝ` on `[0, ∞)` (extended constantly below
`0`). -/
noncomputable def piecewiseLinearFun (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := Nat.floor (max x 0)
  a n + (max x 0 - n) * (a (n + 1) - a n)

private lemma piecewiseLinearFun_eq_on_Icc (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx0 : (n : ℝ) ≤ x)
    (hx1 : x ≤ (n + 1 : ℝ)) :
    piecewiseLinearFun a x = a n + (x - n) * (a (n + 1) - a n) := by
  have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg n).trans hx0
  rw [piecewiseLinearFun, max_eq_left hx_nonneg]
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
      exact_mod_cast Nat.floor_natCast (n + 1)
    rw [hfl]
    push_cast
    ring
  · have hfl : Nat.floor x = n := (Nat.floor_eq_iff hx_nonneg).mpr ⟨hx0, by exact_mod_cast hlt⟩
    rw [hfl]

private lemma piecewiseLinearFun_continuousOn_Icc (a : ℕ → ℝ) :
    ∀ k : ℕ, ContinuousOn (piecewiseLinearFun a) (Set.Icc (0 : ℝ) (k : ℝ)) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, Set.Icc_self]
    exact continuous_const.continuousOn.congr fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]
  | succ k ih =>
    have hunion : Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) =
        Set.Icc (0 : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Nat.cast_add, Nat.cast_one]
      constructor
      · intro hx
        by_cases hxk : x ≤ k
        · exact Or.inl ⟨hx.1, hxk⟩
        · exact Or.inr ⟨le_of_not_ge hxk, hx.2⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨h0, h1.trans (by linarith)⟩
        · exact ⟨(Nat.cast_nonneg k).trans h0, h1⟩
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ih ?_
      (isClosed_Icc (a := (0 : ℝ)) (b := (k : ℝ)))
      (isClosed_Icc (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ)))
    have hseg : ContinuousOn (fun x : ℝ ↦ a k + (x - k) * (a (k + 1) - a k))
        (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      fun_prop
    refine hseg.congr fun x hx ↦ ?_
    exact piecewiseLinearFun_eq_on_Icc a k hx.1
      (by simpa only [Nat.cast_add, Nat.cast_one] using hx.2)

private lemma piecewiseLinearFun_strictMonoOn (a : ℕ → ℝ) (ha_mono : StrictMono a) :
    StrictMonoOn (piecewiseLinearFun a) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hseg : ∀ n : ℕ, StrictMonoOn (piecewiseLinearFun a) (Set.Icc (n : ℝ) (n + 1 : ℝ)) := by
    intro n u hu v hv huv
    rw [piecewiseLinearFun_eq_on_Icc a n hu.1 hu.2,
      piecewiseLinearFun_eq_on_Icc a n hv.1 hv.2]
    have hpos : 0 < a (n + 1) - a n := sub_pos.mpr (ha_mono (Nat.lt_succ_self n))
    nlinarith
  set m := Nat.floor x
  set n := Nat.floor y
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx
  have hm_lt : x < (m + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one x
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le hy
  have hn_lt : y < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one y
  have hmn : m ≤ n := Nat.floor_mono hxy.le
  rcases eq_or_lt_of_le hmn with h_eq | hm_lt_n
  · have hn_le' : (m : ℝ) ≤ y := h_eq ▸ hn_le
    have hn_lt' : y < (m + 1 : ℝ) := h_eq ▸ hn_lt
    exact hseg m ⟨hm_le, hm_lt.le⟩ ⟨hn_le', hn_lt'.le⟩ hxy
  · have h1 : piecewiseLinearFun a x < piecewiseLinearFun a ((m + 1 : ℕ) : ℝ) := by
      refine hseg m ⟨hm_le, hm_lt.le⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩ ?_
      push_cast; exact hm_lt
    have hm1_val : piecewiseLinearFun a ((m + 1 : ℕ) : ℝ) = a (m + 1) := by
      rw [piecewiseLinearFun_eq_on_Icc a (m + 1) le_rfl (by linarith)]
      push_cast; ring
    have hn_val : piecewiseLinearFun a (n : ℝ) = a n := by
      rw [piecewiseLinearFun_eq_on_Icc a n le_rfl (by linarith)]
      ring
    have h2 : a (m + 1) ≤ a n := ha_mono.monotone (Nat.succ_le_of_lt hm_lt_n)
    have h3 : piecewiseLinearFun a (n : ℝ) ≤ piecewiseLinearFun a y := by
      rcases eq_or_lt_of_le hn_le with heq | hlt
      · rw [heq]
      · exact (hseg n ⟨le_rfl, by linarith⟩ ⟨hn_le, hn_lt.le⟩ hlt).le
    linarith

private lemma piecewiseLinearFun_nat (a : ℕ → ℝ) (n : ℕ) : piecewiseLinearFun a (n : ℝ) = a n := by
  rw [piecewiseLinearFun_eq_on_Icc a n le_rfl (by linarith)]
  ring

private lemma piecewiseLinearFun_zero (a : ℕ → ℝ) : piecewiseLinearFun a 0 = a 0 := by
  simpa only [Nat.cast_zero] using piecewiseLinearFun_nat a 0

private lemma piecewiseLinearFun_continuousOn_Ici (a : ℕ → ℝ) :
    ContinuousOn (piecewiseLinearFun a) (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro ⟨x₀, hx₀⟩
  obtain ⟨k, hk⟩ := exists_nat_gt x₀
  have hcont_k := piecewiseLinearFun_continuousOn_Icc a (k + 1)
  have hopen : IsOpen {x : Set.Ici (0 : ℝ) | (x : ℝ) < (k + 1 : ℕ)} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hmem : (⟨x₀, hx₀⟩ : Set.Ici (0 : ℝ)) ∈ {x : Set.Ici (0 : ℝ) | (x : ℝ) < (k + 1 : ℕ)} := by
    change x₀ < (k + 1 : ℕ)
    push_cast; linarith
  have hsub : {x : Set.Ici (0 : ℝ) | (x : ℝ) < (k + 1 : ℕ)} ⊆
      Subtype.val ⁻¹' Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := fun ⟨_, hx⟩ hlt ↦ ⟨hx, hlt.le⟩
  have hc_sub : ContinuousOn (Set.domRestrict (Set.Ici (0 : ℝ)) (piecewiseLinearFun a))
      {x : Set.Ici (0 : ℝ) | (x : ℝ) < (k + 1 : ℕ)} :=
    hcont_k.comp continuous_subtype_val.continuousOn hsub
  exact hc_sub.continuousAt (hopen.mem_nhds hmem)

/-- Piecewise-linear self-homeomorphism of `Set.Ici (0 : ℝ)` interpolating a strictly increasing,
unbounded sequence `a : ℕ → ℝ` with `a 0 = 0`. -/
noncomputable def piecewiseLinearIciZero (a : ℕ → ℝ) (ha0 : a 0 = 0) (ha_mono : StrictMono a)
    (ha_top : Tendsto a atTop atTop) : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) :=
  let f : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun x ↦ ⟨piecewiseLinearFun a x.1, by
    rcases eq_or_lt_of_le x.2 with h0 | hpos
    · rw [← h0, piecewiseLinearFun_zero, ha0]
      exact Set.mem_Ici.mpr le_rfl
    · have h0 : piecewiseLinearFun a 0 < piecewiseLinearFun a x.1 :=
        piecewiseLinearFun_strictMonoOn a ha_mono le_rfl x.2 hpos
      rw [piecewiseLinearFun_zero, ha0] at h0
      exact h0.le⟩
  have hf_strict : StrictMono f := fun x y hxy ↦ by
    exact piecewiseLinearFun_strictMonoOn a ha_mono x.2 y.2 hxy
  have hf_surj : Function.Surjective f := by
    intro ⟨y, hy⟩
    have hcont : ContinuousOn (piecewiseLinearFun a) (Set.Ici 0) :=
      piecewiseLinearFun_continuousOn_Ici a
    obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp ha_top y
    have hn_le : y ≤ a n := hn n le_rfl
    have h0 : piecewiseLinearFun a 0 = 0 := by rw [piecewiseLinearFun_zero, ha0]
    have hcc : Set.Icc (0 : ℝ) (n : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
    have him : y ∈ piecewiseLinearFun a '' Set.Icc (0 : ℝ) (n : ℝ) :=
      intermediate_value_Icc (Nat.cast_nonneg n) (hcont.mono hcc)
        ⟨h0.le.trans hy, (piecewiseLinearFun_nat a n).symm ▸ hn_le⟩
    obtain ⟨x, hx, hxe⟩ := him
    exact ⟨⟨x, hx.1⟩, Subtype.ext hxe⟩
  (hf_strict.orderIsoOfSurjective f hf_surj).toHomeomorph

/-- Evaluation of `piecewiseLinearIciZero` at natural numbers `n : ℕ`. -/
@[simp, grind =] theorem coe_piecewiseLinearIciZero_nat (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (n : ℕ) :
    (piecewiseLinearIciZero a ha0 ha_mono ha_top ⟨n, Nat.cast_nonneg n⟩ : ℝ) = a n :=
  piecewiseLinearFun_nat a n

private noncomputable def shrinkSeq (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (shrinkSeq b n + min (b n) (shrinkSeq b n + 1)) / 2

private lemma shrinkSeq_zero (b : ℕ → ℝ) : shrinkSeq b 0 = 0 := rfl

private lemma shrinkSeq_lt_of_mono {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_mono : Monotone b) : ∀ n : ℕ, shrinkSeq b n < b n := by
  intro n
  induction n with
  | zero => simpa only [shrinkSeq_zero] using hb_pos 0
  | succ n ih =>
    rw [shrinkSeq]
    have hmin : min (b n) (shrinkSeq b n + 1) ≤ b n := min_le_left _ _
    have hbn : b n ≤ b (n + 1) := hb_mono (Nat.le_succ n)
    linarith

private lemma shrinkSeq_strictMono {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_mono : Monotone b) : StrictMono (shrinkSeq b) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [shrinkSeq]
  have hlt : shrinkSeq b n < b n := shrinkSeq_lt_of_mono hb_pos hb_mono n
  have hmin : shrinkSeq b n < min (b n) (shrinkSeq b n + 1) := lt_min hlt (by linarith)
  linarith

private lemma shrinkSeq_tendsto {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) :
    Tendsto (shrinkSeq b) atTop atTop := by
  have hsm := shrinkSeq_strictMono hb_pos hb_mono
  rw [tendsto_atTop_atTop]
  intro L
  by_contra! hnot
  have hbdd : ∀ n : ℕ, shrinkSeq b n < L := fun n ↦ by
    obtain ⟨m, hm⟩ := hnot n
    exact lt_of_le_of_lt (hsm.monotone hm.1) hm.2
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hb_top (L + 1)
  have hstep : ∀ k : ℕ, shrinkSeq b (N + k) = shrinkSeq b N + (k : ℝ) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, shrinkSeq]
      have hk_lt : shrinkSeq b (N + k) < L := hbdd (N + k)
      have hbk : L + 1 ≤ b (N + k) := hN (N + k) (Nat.le_add_right N k)
      have hmin_eq : min (b (N + k)) (shrinkSeq b (N + k) + 1) = shrinkSeq b (N + k) + 1 :=
        min_eq_right (by linarith)
      rw [hmin_eq, ih]
      push_cast
      ring
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (L - shrinkSeq b N))
  have hbad := hbdd (N + k)
  rw [hstep k] at hbad
  linarith

private noncomputable def tailInfSeq (b : ℕ → ℝ) (hb_top : Tendsto b atTop atTop) (n : ℕ) : ℝ :=
  let N := Classical.choose (tendsto_atTop_atTop.mp hb_top (b n))
  (Finset.Icc n (max n N)).inf' (Finset.nonempty_Icc.mpr (le_max_left n N)) b

private lemma tailInfSeq_pos {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_top : Tendsto b atTop atTop) (n : ℕ) : 0 < tailInfSeq b hb_top n := by
  rw [tailInfSeq, Finset.lt_inf'_iff]
  exact fun m _ ↦ hb_pos m

private lemma tailInfSeq_le {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop)
    {n m : ℕ} (hnm : n ≤ m) : tailInfSeq b hb_top n ≤ b m := by
  rw [tailInfSeq]
  set N := Classical.choose (tendsto_atTop_atTop.mp hb_top (b n))
  have hN : ∀ k ≥ N, b n ≤ b k := Classical.choose_spec (tendsto_atTop_atTop.mp hb_top (b n))
  by_cases hm : m ≤ max n N
  · exact Finset.inf'_le b (Finset.mem_Icc.mpr ⟨hnm, hm⟩)
  · have hm_ge : N ≤ m := (le_max_right n N).trans (le_of_not_ge hm)
    exact (Finset.inf'_le b (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left n N⟩)).trans (hN m hm_ge)

private lemma tailInfSeq_mono {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) :
    Monotone (tailInfSeq b hb_top) := by
  intro m n hmn
  dsimp only [tailInfSeq]
  rw [Finset.le_inf'_iff]
  intro k hk
  exact tailInfSeq_le hb_top (hmn.trans (Finset.mem_Icc.mp hk).1)

private lemma tailInfSeq_tendsto {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) :
    Tendsto (tailInfSeq b hb_top) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hb_top B
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [tailInfSeq, Finset.le_inf'_iff]
  intro k hk
  exact hN k (hn.trans (Finset.mem_Icc.mp hk).1)

/-- Given any sequence `b : ℕ → ℝ` with `∀ n, 0 < b n` and `b n → ∞`, there exists a
self-homeomorphism `φ` of `Set.Ici (0 : ℝ)` such that `φ (n + 1) < b n` for every `n : ℕ`. -/
theorem exists_iciZero_nat_succ_lt {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_top : Tendsto b atTop atTop) :
    ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ),
      ∀ n : ℕ, (φ ⟨(n : ℝ) + 1, Set.mem_Ici.mpr (by positivity)⟩ : ℝ) < b n := by
  let c := tailInfSeq b hb_top
  have hc_pos : ∀ n, 0 < c n := tailInfSeq_pos hb_pos hb_top
  have hc_mono : Monotone c := tailInfSeq_mono hb_top
  have hc_top : Tendsto c atTop atTop := tailInfSeq_tendsto hb_top
  refine ⟨piecewiseLinearIciZero (shrinkSeq c) (shrinkSeq_zero c)
      (shrinkSeq_strictMono hc_pos hc_mono) (shrinkSeq_tendsto hc_pos hc_mono hc_top), fun n ↦ ?_⟩
  have hcoe : (⟨(n : ℝ) + 1, Set.mem_Ici.mpr (by positivity)⟩ : Set.Ici (0 : ℝ)) =
      ⟨((n + 1 : ℕ) : ℝ), Nat.cast_nonneg (n + 1)⟩ := Subtype.ext (by push_cast; rfl)
  rw [hcoe, coe_piecewiseLinearIciZero_nat]
  have h2 : shrinkSeq c (n + 1) < c n := by
    rw [shrinkSeq]
    have hlt := shrinkSeq_lt_of_mono hc_pos hc_mono n
    have hmin : min (c n) (shrinkSeq c n + 1) ≤ c n := min_le_left _ _
    linarith
  exact h2.trans_le (tailInfSeq_le hb_top le_rfl)

end PiecewiseLinear

end HalfLineHomeomorph

end Papers.arxiv_2512_14918
