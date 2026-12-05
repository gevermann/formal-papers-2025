module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignon Oussa, "Translation--Modulation
   Identities, Ergodic Log-Products and a Conditional Obstruction for Schwartz Functions",
   arXiv:2508.18529, https://arxiv.org/abs/2508.18529. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18529.MonotheticTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Circle.AddCircle

/-!
# Coset-Torus Haar Decomposition for Monothetic Torus Subgroups

This module parameterizes the normalized Haar probability measure
`TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))` on
$H = \overline{\langle \mathrm{torusExpVec}\, y \rangle} \subseteq (S^1)^n$ as a finite average
of continuous torus pushforwards of `volume` on `UnitAddTorus (Fin d)`.

Decomposing $\mathbb{Q} + \sum_{k=1}^n \mathbb{Q} y_k$ over a $\mathbb{Q}$-basis modulo
$\mathbb{Q}$ produces a common denominator $q \ge 1$ and $\mathbb{Q}$-linearly independent slopes
$(1, \beta_1, \dots, \beta_d)$. Kronecker's density theorem on `UnitAddTorus (Fin d)` then shows
that the integer multiples of $\bar{\beta}$ are dense, so the torus homomorphism
$\Phi : \mathbb{T}^d \to H$ covers the connected component of $H$ (and every coset $\psi_r$ is
surjective onto $H$ when $H$ is preconnected). Unique ergodicity of `monotheticRotation` forces
the Haar measure of $H$ to coincide with the uniform average of the pushforwards along the $q$
cosets $\psi_r$.

## Main declarations

* `Papers.«arxiv-2508.18529».torusExpVec`: coordinatewise exponential map
  $y \mapsto (e^{2\pi i y_k})_k$ from $\mathbb{R}^n$ to $(S^1)^n$, together with algebraic and
  continuity API lemmas (`torusExpVec_def`, `torusExpVec_apply`, `torusExpVec_zero`,
  `torusExpVec_add`, `torusExpVec_neg`, `torusExpVec_zsmul`, `continuous_torusExpVec`).
* `Papers.«arxiv-2508.18529».exists_coset_torus_haar_decomp`: decomposition of
  `TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))` as an average over `Fin q` of
  continuous pushforwards from `UnitAddTorus (Fin d)` with monomial evaluation formulas and
  surjectivity on preconnected subgroups.

## Source correspondence

* `hrt.tex` (`arXiv:2508.18529`, 2025-12-13 revision, Section 2):
  - Supports `\label{eq:phi-def}` and `\label{eq:C-def}` (lines 151--167) by decomposing Haar
    measure on $H = \overline{\langle u \rangle}$ into finite coset slices of compact tori.
-/

@[expose] public section
noncomputable section

open Filter Set Function MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2508_18529

section TorusExpVec

/-- Coordinatewise exponential map $y \mapsto (e^{2\pi i y_1}, \dots, e^{2\pi i y_n})$ from
$\mathbb{R}^n$ into $(S^1)^n$. -/
noncomputable def torusExpVec {n : ℕ} (y : Fin n → ℝ) : Fin n → Circle :=
  fun k ↦ Circle.exp (2 * Real.pi * y k)

/-- Definitional formula for `torusExpVec`. -/
lemma torusExpVec_def {n : ℕ} (y : Fin n → ℝ) :
    torusExpVec y = fun k ↦ Circle.exp (2 * Real.pi * y k) :=
  rfl

/-- Coordinatewise evaluation of `torusExpVec y` at index $k$. -/
@[simp, grind =]
lemma torusExpVec_apply {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    torusExpVec y k = Circle.exp (2 * Real.pi * y k) :=
  rfl

/-- `torusExpVec` sends the zero vector $0 \in \mathbb{R}^n$ to the identity $1 \in (S^1)^n$. -/
@[simp, grind =]
lemma torusExpVec_zero {n : ℕ} : torusExpVec (0 : Fin n → ℝ) = 1 := by
  ext k
  simp

/-- Additivity of `torusExpVec`: $\mathrm{torusExpVec}(x + y) = \mathrm{torusExpVec}(x)
\mathrm{torusExpVec}(y)$. -/
lemma torusExpVec_add {n : ℕ} (x y : Fin n → ℝ) :
    torusExpVec (x + y) = torusExpVec x * torusExpVec y := by
  ext k
  simp [mul_add, Circle.exp_add]

/-- Negation identity for `torusExpVec`: $\mathrm{torusExpVec}(-y) = \mathrm{torusExpVec}(y)^{-1}$.
-/
lemma torusExpVec_neg {n : ℕ} (y : Fin n → ℝ) :
    torusExpVec (-y) = (torusExpVec y)⁻¹ := by
  ext k
  simp [Circle.exp_neg]

/-- Integer scalar-multiple identity for `torusExpVec`:
$\mathrm{torusExpVec}(m \cdot y) = \mathrm{torusExpVec}(y)^m$. -/
lemma torusExpVec_zsmul {n : ℕ} (m : ℤ) (y : Fin n → ℝ) :
    torusExpVec (m • y) = torusExpVec y ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [add_smul, one_smul, torusExpVec_add, ih, zpow_add_one]
  | pred k ih =>
    rw [sub_eq_add_neg, add_smul, neg_one_smul, torusExpVec_add, ih, torusExpVec_neg,
      ← zpow_neg_one, ← zpow_add]

/-- Continuity of `torusExpVec`. -/
@[fun_prop]
theorem continuous_torusExpVec {n : ℕ} : Continuous (torusExpVec (n := n)) := by
  unfold torusExpVec
  fun_prop

end TorusExpVec

section CosetTorusDecomp

private lemma exists_rat_indep_decomp {n : ℕ} (y : Fin n → ℝ) :
    ∃ (d : ℕ) (β : Fin d → ℝ) (q : ℕ) (a : Fin n → ℤ) (m : Fin n → Fin d → ℤ),
      LinearIndependent ℚ (Fin.cons (1 : ℝ) β) ∧
      0 < q ∧
      ∀ k : Fin n, (q : ℝ) * y k = (a k : ℝ) + ∑ r : Fin d, (m k r : ℝ) * β r := by
  classical
  let S : Set ℝ := insert (1 : ℝ) (Set.range y)
  have hS_fin : S.Finite := (Set.finite_range y).insert 1
  let W : Submodule ℚ ℝ := Submodule.span ℚ S
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ hS_fin
  let e₀ : W := ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩
  let L₀ : Submodule ℚ W := Submodule.span ℚ {e₀}
  let Q := W ⧸ L₀
  let d : ℕ := Module.finrank ℚ Q
  let bQ : Module.Basis (Fin d) ℚ Q := Module.finBasis ℚ Q
  have hsurj : Function.Surjective (Submodule.mkQ L₀) := Submodule.mkQ_surjective L₀
  let wLift : Fin d → W := fun r ↦ (hsurj (bQ r)).choose
  have hwLift : ∀ r : Fin d, Submodule.mkQ L₀ (wLift r) = bQ r := fun r ↦
    (hsurj (bQ r)).choose_spec
  let β : Fin d → ℝ := fun r ↦ (wLift r : ℝ)
  have hlin : LinearIndependent ℚ (Fin.cons (1 : ℝ) β) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
    have hgW : g 0 • e₀ + ∑ r : Fin d, g r.succ • wLift r = 0 := by
      ext
      simpa [e₀, β, Fin.cons_succ] using hg
    have hgQ : ∑ r : Fin d, g r.succ • bQ r = 0 := by
      have hmk := congr_arg (Submodule.mkQ L₀) hgW
      have he₀ : Submodule.mkQ L₀ e₀ = 0 :=
        (Submodule.Quotient.mk_eq_zero L₀).mpr (Submodule.mem_span_singleton_self e₀)
      simpa [map_add, map_smul, map_sum, he₀, hwLift] using hmk
    have hsucc : ∀ r : Fin d, g r.succ = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun r ↦ g r.succ) hgQ
    have h0 : g 0 = 0 := by
      have hg0 : (g 0 : ℝ) = ((0 : ℚ) : ℝ) := by
        simpa [hsucc, Rat.smul_def] using hg
      exact Rat.cast_injective hg0
    intro i
    refine Fin.cases h0 hsucc i
  have hy_rat : ∀ k : Fin n, ∃ (c₀ : ℚ) (c : Fin d → ℚ),
      y k = (c₀ : ℝ) + ∑ r : Fin d, (c r : ℝ) * β r := fun k ↦ by
    let yW : W := ⟨y k, Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨k, rfl⟩)⟩
    let c : Fin d → ℚ := fun r ↦ bQ.repr (Submodule.mkQ L₀ yW) r
    have hdiff_ker : yW - ∑ r : Fin d, c r • wLift r ∈ L₀ := by
      rw [← Submodule.ker_mkQ L₀, LinearMap.mem_ker, map_sub, map_sum]
      simp_rw [LinearMap.map_smul, hwLift]
      exact sub_eq_zero.mpr (bQ.sum_repr (Submodule.mkQ L₀ yW)).symm
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hdiff_ker
    refine ⟨c₀, c, ?_⟩
    have hval := congr_arg (Subtype.val : W → ℝ) (eq_add_of_sub_eq hc₀.symm)
    simpa [yW, e₀, β, Rat.smul_def] using hval
  let c₀ : Fin n → ℚ := fun k ↦ (hy_rat k).choose
  let c : Fin n → Fin d → ℚ := fun k ↦ (hy_rat k).choose_spec.choose
  have hy_eq : ∀ k : Fin n, y k = (c₀ k : ℝ) + ∑ r : Fin d, (c k r : ℝ) * β r := fun k ↦
    (hy_rat k).choose_spec.choose_spec
  let q : ℕ := (∏ k : Fin n, (c₀ k).den) * (∏ k : Fin n, ∏ r : Fin d, (c k r).den)
  have hq_pos : 0 < q := mul_pos (Finset.prod_pos fun k _ ↦ (c₀ k).den_pos)
    (Finset.prod_pos fun k _ ↦ Finset.prod_pos fun r _ ↦ (c k r).den_pos)
  have clear_rat : ∀ {r : ℚ}, r.den ∣ q → ((r.num * ↑(q / r.den) : ℤ) : ℝ) = (q : ℝ) * (r : ℝ) := by
    intro r hdvd
    have hmul : (r.den : ℝ) * ((q / r.den : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, ← hmul]
    field_simp
  let a : Fin n → ℤ := fun k ↦ (c₀ k).num * ↑(q / (c₀ k).den)
  let m : Fin n → Fin d → ℤ := fun k r ↦ (c k r).num * ↑(q / (c k r).den)
  refine ⟨d, β, q, a, m, hlin, hq_pos, fun k ↦ ?_⟩
  have hdvd₀ : (c₀ k).den ∣ q :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _
  have hdvd_c : ∀ r : Fin d, (c k r).den ∣ q := fun r ↦
    dvd_mul_of_dvd_right (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
      (Finset.dvd_prod_of_mem (fun j ↦ ∏ s : Fin d, (c j s).den) (Finset.mem_univ k))) _
  rw [hy_eq k, mul_add, Finset.mul_sum, ← clear_rat hdvd₀]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc, ← clear_rat (hdvd_c r)]

private lemma denseRange_zsmul_unitAddTorus_of_linearIndependent {d : ℕ} {β : Fin d → ℝ}
    (hlin : LinearIndependent ℚ (Fin.cons (1 : ℝ) β)) :
    DenseRange (fun s : ℤ ↦ s • (fun r : Fin d ↦ (β r : UnitAddCircle))) := by
  let HZ : AddSubgroup (Fin d → ℝ) :=
    { carrier := {v | ∀ r : Fin d, ∃ z : ℤ, v r = z}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := fun ha hb r ↦ by
        obtain ⟨za, hza⟩ := ha r
        obtain ⟨zb, hzb⟩ := hb r
        exact ⟨za + zb, by simp [hza, hzb]⟩
      neg_mem' := fun ha r ↦ by
        obtain ⟨za, hza⟩ := ha r
        exact ⟨-za, by simp [hza]⟩ }
  let G : AddSubgroup (Fin d → ℝ) := HZ ⊔ AddSubgroup.zmultiples β
  have hG_dense : Dense (G : Set (Fin d → ℝ)) := by
    rw [AddSubgroup.dense_iff_forall_dual_eq_zero]
    intro f hf
    have he_int : ∀ r : Fin d, ∃ z : ℤ, f (Pi.single r (1 : ℝ)) = z := fun r ↦ by
      refine hf _ (AddSubgroup.mem_sup_left fun j ↦ ?_)
      classical
      by_cases hj : j = r
      · subst hj; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩
    choose z hz using he_int
    obtain ⟨z₀, hz₀⟩ := hf β (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples β))
    have hβ_sum : β = ∑ r : Fin d, β r • Pi.single r (1 : ℝ) := by
      ext r
      classical
      simp [Pi.single_apply]
    have hrel_real : ((-z₀ : ℚ) : ℝ) * 1 + ∑ r : Fin d, ((z r : ℚ) : ℝ) * β r = 0 := by
      have hfβ : f β = ∑ r : Fin d, (z r : ℝ) * β r := by
        conv_lhs => rw [hβ_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [LinearMap.map_smul, hz r, smul_eq_mul, mul_comm]
      rw [hz₀] at hfβ
      push_cast
      linarith
    let cQ : Fin (d + 1) → ℚ := Fin.cons (-z₀ : ℚ) (fun r ↦ (z r : ℚ))
    let vR : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) β
    have hrel_q : ∑ i : Fin (d + 1), cQ i • vR i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [cQ, vR, Rat.smul_def] using hrel_real
    have hz_zero : ∀ r : Fin d, z r = 0 := fun r ↦ by
      have hq := Fintype.linearIndependent_iff.mp hlin cQ hrel_q r.succ
      simpa [cQ] using hq
    refine LinearMap.ext fun v ↦ ?_
    have hv_sum : v = ∑ r : Fin d, v r • Pi.single r (1 : ℝ) := by
      ext r
      classical
      simp [Pi.single_apply]
    rw [hv_sum, map_sum]
    simp [hz, hz_zero]
  let π : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x r ↦ (x r : UnitAddCircle)
  have hπ_cont : Continuous π := TauCeti.UnitAddTorus.isOpenQuotientMap_coe.continuous
  have hπ_surj : Function.Surjective π := TauCeti.UnitAddTorus.surjective_coe
  have himg_dense : Dense (π '' (G : Set (Fin d → ℝ))) :=
    hπ_surj.denseRange.dense_image hπ_cont hG_dense
  refine himg_dense.mono ?_
  rintro _ ⟨x, hxG, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_sup] at hxG
  obtain ⟨v, hv, w', hw', rfl⟩ := hxG
  obtain ⟨s, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw'
  choose zv hzv using hv
  refine ⟨s, ?_⟩
  dsimp only
  have hsπ : (s • fun r : Fin d ↦ (β r : UnitAddCircle)) = π (s • β) := by
    ext r
    dsimp only [π, Pi.smul_apply]
    rw [QuotientAddGroup.mk_zsmul]
  rw [hsπ]
  exact TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨zv, by ext r; simp [hzv r, add_comm]⟩

private lemma circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Circle.exp_add, ih, Finset.prod_cons]

private lemma measure_finset_sum_apply' {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_cons]

private lemma surjective_coset_of_preconnected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [PreconnectedSpace G] {d q : ℕ} (hq_pos : 0 < q) {g : G}
    (hd : DenseRange (fun j : ℤ ↦ g ^ j)) {ΦH : UnitAddTorus (Fin d) → G} (hΦH_cont : Continuous ΦH)
    (hΦH_zero : ΦH 0 = 1) (hΦH_add : ∀ θ₁ θ₂, ΦH (θ₁ + θ₂) = ΦH θ₁ * ΦH θ₂)
    (hΦH_neg : ∀ θ, ΦH (-θ) = (ΦH θ)⁻¹) {barβ : UnitAddTorus (Fin d)}
    (hΦH_zsmul_barβ : ∀ s : ℤ, ΦH (s • barβ) = (g ^ q) ^ s) (rem : Fin q) :
    Function.Surjective (fun θ ↦ g ^ rem.1 * ΦH θ) := by
  let K : Set G := Set.range ΦH
  have hK_closed : IsClosed K := (isCompact_range hΦH_cont).isClosed
  have hK_one : (1 : G) ∈ K := ⟨0, hΦH_zero⟩
  have hK_mul : ∀ {x y : G}, x ∈ K → y ∈ K → x * y ∈ K := by
    rintro _ _ ⟨θ₁, rfl⟩ ⟨θ₂, rfl⟩
    exact ⟨θ₁ + θ₂, hΦH_add θ₁ θ₂⟩
  have hK_inv : ∀ {x : G}, x ∈ K → x⁻¹ ∈ K := by
    rintro _ ⟨θ, rfl⟩
    exact ⟨-θ, hΦH_neg θ⟩
  have hcov_closed : IsClosed (⋃ r : Fin q, (g ^ r.1 * ·) '' K) :=
    isClosed_iUnion_of_finite fun r ↦ (Homeomorph.mulLeft (g ^ r.1)).isClosed_image.mpr hK_closed
  have hcov_univ : (⋃ r : Fin q, (g ^ r.1 * ·) '' K) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hd.closure_eq]
    refine closure_minimal ?_ hcov_closed
    rintro _ ⟨j, rfl⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    let rNat : ℕ := (j % (q : ℤ)).toNat
    have hrNat_lt : rNat < q := by
      have hlt : j % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos j hqZ
      have hnn : 0 ≤ j % (q : ℤ) := Int.emod_nonneg j hqZ.ne'
      omega
    have hrNat_eq : (rNat : ℤ) = j % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg j hqZ.ne')
    let rFin : Fin q := ⟨rNat, hrNat_lt⟩
    let s : ℤ := j / (q : ℤ)
    refine Set.mem_iUnion.mpr ⟨rFin, ⟨ΦH (s • barβ), ⟨s • barβ, rfl⟩, ?_⟩⟩
    dsimp only
    rw [hΦH_zsmul_barβ s, ← zpow_natCast g q, ← zpow_mul, ← zpow_natCast g rFin.1, ← zpow_add]
    change g ^ ((rNat : ℤ) + (q : ℤ) * s) = g ^ j
    congr 1
    have hdiv := Int.emod_add_mul_ediv j (q : ℤ)
    linarith [hrNat_eq, hdiv]
  have hK_compl_eq : Kᶜ = ⋃ (r : Fin q) (_ : g ^ r.1 ∉ K), (g ^ r.1 * ·) '' K := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hxK
      have hxU : x ∈ ⋃ r : Fin q, (g ^ r.1 * ·) '' K := hcov_univ.symm ▸ Set.mem_univ x
      rw [Set.mem_iUnion] at hxU
      obtain ⟨r, y', hy'K, rfl⟩ := hxU
      refine ⟨r, fun hgK ↦ hxK (hK_mul hgK hy'K), y', hy'K, rfl⟩
    · rintro ⟨r, hg_not_K, y', hy'K, rfl⟩ hxK
      exact hg_not_K (by simpa [mul_assoc] using hK_mul hxK (hK_inv hy'K))
  have hK_open : IsOpen K := by
    rw [← isClosed_compl_iff, hK_compl_eq]
    exact isClosed_iUnion_of_finite fun r ↦ isClosed_iUnion_of_finite fun _ ↦
      (Homeomorph.mulLeft (g ^ r.1)).isClosed_image.mpr hK_closed
  have hK_univ : K = Set.univ :=
    (isClopen_iff.mp ⟨hK_closed, hK_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, hK_one⟩)
  intro x
  obtain ⟨θ, hθ⟩ : (g ^ rem.1)⁻¹ * x ∈ K := hK_univ.symm ▸ Set.mem_univ _
  exact ⟨θ, by simp [hθ, mul_inv_cancel_left]⟩

/-- Coset-torus decomposition of `TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))`:
there exist a torus dimension $d$, a positive integer $q > 0$, integer exponents
$m \in \mathbb{Z}^{n \times d}$, and continuous maps $\psi_r : \mathbb{T}^d \to H$
($r \in \mathrm{Fin}\,q$) with $\psi_r(0) = g^r$ whose `volume` pushforwards average to
`TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y))`, and such that when $H$ is
preconnected each $\psi_r$ is surjective onto $H$. -/
theorem exists_coset_torus_haar_decomp {n : ℕ} (y : Fin n → ℝ) :
    ∃ (d : ℕ) (q : ℕ) (_ : 0 < q) (m : Fin n → Fin d → ℤ)
      (ψ : Fin q → UnitAddTorus (Fin d) → TauCeti.closedZpowers (torusExpVec y)),
      (∀ rem : Fin q, Continuous (ψ rem)) ∧
      (∀ (rem : Fin q) (θ : UnitAddTorus (Fin d)) (k : Fin n),
        ((ψ rem θ).1 k : ℂ) = ((torusExpVec y k ^ rem.1 : Circle) : ℂ) *
          ∏ r : Fin d, (fourier 1 (θ r)) ^ (m k r)) ∧
      (∀ rem : Fin q, (ψ rem 0).1 = (torusExpVec y) ^ (rem.1 : ℤ)) ∧
      (PreconnectedSpace (TauCeti.closedZpowers (torusExpVec y)) →
        ∀ rem : Fin q, Function.Surjective (ψ rem)) ∧
      TauCeti.haarProb (TauCeti.closedZpowers (torusExpVec y)) =
        ((q : ℝ≥0∞)⁻¹) • ∑ rem : Fin q,
          (volume : Measure (UnitAddTorus (Fin d))).map (ψ rem) := by
  obtain ⟨d, β, q, a, m, hlin, hq_pos, hq_eq⟩ := exists_rat_indep_decomp y
  let u : Fin n → Circle := torusExpVec y
  let g : TauCeti.closedZpowers u := ⟨u, TauCeti.mem_closedZpowers u⟩
  let barβ : UnitAddTorus (Fin d) := fun r ↦ (β r : UnitAddCircle)
  let Φ : UnitAddTorus (Fin d) → (Fin n → Circle) := fun θ k ↦
    ∏ r : Fin d, (AddCircle.toCircle (θ r)) ^ (m k r)
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [Φ]
    fun_prop
  have hΦ_zero : Φ 0 = 1 := by
    ext k
    simp [Φ]
  have hΦ_add : ∀ θ₁ θ₂ : UnitAddTorus (Fin d), Φ (θ₁ + θ₂) = Φ θ₁ * Φ θ₂ := fun θ₁ θ₂ ↦ by
    ext k
    simp only [Φ, Pi.add_apply, Pi.mul_apply, AddCircle.toCircle_add, mul_zpow,
      Finset.prod_mul_distrib]
  have hΦ_neg : ∀ θ : UnitAddTorus (Fin d), Φ (-θ) = (Φ θ)⁻¹ := fun θ ↦ by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hΦ_add, neg_add_cancel, hΦ_zero]
  have hΦ_zsmul : ∀ (s : ℤ) (θ : UnitAddTorus (Fin d)), Φ (s • θ) = (Φ θ) ^ s := fun s θ ↦ by
    induction s with
    | zero => simp [hΦ_zero]
    | succ s ih =>
      rw [add_smul, one_smul, hΦ_add, ih, zpow_add_one]
    | pred s ih =>
      rw [sub_eq_add_neg, add_smul, neg_one_smul, hΦ_add, ih, hΦ_neg, ← zpow_neg_one, ← zpow_add]
  have hΦ_barβ : Φ barβ = u ^ q := by
    ext k
    simp only [Φ, barβ, u, torusExpVec_apply, Pi.pow_apply]
    have hprod : (∏ r : Fin d, (AddCircle.toCircle (β r : UnitAddCircle)) ^ (m k r)) =
        Circle.exp (2 * Real.pi * ∑ r : Fin d, (m k r : ℝ) * β r) := by
      have hterm : ∀ r : Fin d, (AddCircle.toCircle (β r : UnitAddCircle)) ^ (m k r) =
          Circle.exp (2 * Real.pi * ((m k r : ℝ) * β r)) := fun r ↦ by
        rw [AddCircle.toCircle_apply_mk, div_one, ← Circle.exp_intCast_mul]
        congr 1
        ring
      simp_rw [hterm, Finset.mul_sum]
      exact (circle_exp_sum _ _).symm
    rw [hprod]
    have hsum_eq : ∑ r : Fin d, (m k r : ℝ) * β r = (q : ℝ) * y k - (a k : ℝ) := by
      linarith [hq_eq k]
    rw [hsum_eq, mul_sub, sub_eq_add_neg, Circle.exp_add]
    have hint_one : Circle.exp (-(2 * Real.pi * (a k : ℝ))) = 1 := by
      rw [show -(2 * Real.pi * (a k : ℝ)) = ((-a k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Circle.exp_int_mul_two_pi (-a k)
    rw [hint_one, mul_one, ← Circle.exp_natCast_mul]
    have harg : 2 * Real.pi * ((q : ℝ) * y k) = (q : ℝ) * (2 * Real.pi * y k) := by ring
    rw [harg]
  have hd_barβ : DenseRange (fun s : ℤ ↦ s • barβ) :=
    denseRange_zsmul_unitAddTorus_of_linearIndependent hlin
  have hΦ_mem : ∀ θ : UnitAddTorus (Fin d), Φ θ ∈ TauCeti.closedZpowers u := fun θ ↦ by
    refine (TauCeti.isClosed_closedZpowers u).closure_subset_iff.mpr ?_
      (map_mem_closure hΦ_cont (hd_barβ θ) fun x hx ↦ Set.mem_image_of_mem Φ hx)
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [hΦ_zsmul, hΦ_barβ, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem _ (TauCeti.mem_closedZpowers u) ((q : ℤ) * s)
  let ΦH : UnitAddTorus (Fin d) → TauCeti.closedZpowers u := fun θ ↦ ⟨Φ θ, hΦ_mem θ⟩
  have hΦH_cont : Continuous ΦH := hΦ_cont.subtype_mk hΦ_mem
  have hΦH_zero : ΦH 0 = 1 := Subtype.ext hΦ_zero
  have hΦH_add : ∀ θ₁ θ₂ : UnitAddTorus (Fin d), ΦH (θ₁ + θ₂) = ΦH θ₁ * ΦH θ₂ := fun θ₁ θ₂ ↦
    Subtype.ext (hΦ_add θ₁ θ₂)
  have hΦH_neg : ∀ θ : UnitAddTorus (Fin d), ΦH (-θ) = (ΦH θ)⁻¹ := fun θ ↦
    Subtype.ext (hΦ_neg θ)
  have hΦH_barβ : ΦH barβ = g ^ q := Subtype.ext hΦ_barβ
  let ψ : Fin q → UnitAddTorus (Fin d) → TauCeti.closedZpowers u := fun rem θ ↦ g ^ rem.1 * ΦH θ
  have hψ_cont : ∀ rem : Fin q, Continuous (ψ rem) := fun rem ↦
    continuous_const.mul hΦH_cont
  have hψ_eval : ∀ (rem : Fin q) (θ : UnitAddTorus (Fin d)) (k : Fin n),
      ((ψ rem θ).1 k : ℂ) = ((torusExpVec y k ^ rem.1 : Circle) : ℂ) *
        ∏ r : Fin d, (fourier 1 (θ r)) ^ (m k r) := fun rem θ k ↦ by
    change ((u ^ rem.1 * Φ θ) k : ℂ) = _
    simp only [Pi.mul_apply, Pi.pow_apply, Circle.coe_mul, Φ]
    congr 1
    rw [show ((∏ r : Fin d, (AddCircle.toCircle (θ r)) ^ (m k r) : Circle) : ℂ) =
      ∏ r : Fin d, (((AddCircle.toCircle (θ r)) ^ (m k r) : Circle) : ℂ) from
      map_prod Circle.coeHom _ _]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Circle.coe_zpow, fourier_one]
  have hψ_zero : ∀ rem : Fin q, (ψ rem 0).1 = (torusExpVec y) ^ (rem.1 : ℤ) := fun rem ↦ by
    simp [ψ, hΦH_zero, g, u, zpow_natCast]
  have hdense_g : DenseRange (fun j : ℤ ↦ g ^ j) := by
    simpa [DenseRange, Subgroup.coe_zpowers, g] using
      Subgroup.dense_iff_topologicalClosure_eq_top.mpr
        (TauCeti.topologicallyGenerates_closedZpowers u)
  have hψ_surj : PreconnectedSpace (TauCeti.closedZpowers u) →
      ∀ rem : Fin q, Function.Surjective (ψ rem) := fun hprec rem ↦ by
    let _ := hprec
    exact surjective_coset_of_preconnected (barβ := barβ) hq_pos hdense_g hΦH_cont hΦH_zero
      hΦH_add hΦH_neg (fun s ↦ Subtype.ext (by simp [ΦH, hΦ_zsmul, hΦ_barβ, g])) rem
  let μParam : Measure (TauCeti.closedZpowers u) :=
    ((q : ℝ≥0∞)⁻¹) • ∑ rem : Fin q, (volume : Measure (UnitAddTorus (Fin d))).map (ψ rem)
  have hq_ne_zero : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hq_ne_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hμ_prob : IsProbabilityMeasure μParam := ⟨by
    simp only [μParam, smul_apply, measure_finset_sum_apply', smul_eq_mul]
    have hterm : ∀ rem : Fin q,
        ((volume : Measure (UnitAddTorus (Fin d))).map (ψ rem)) Set.univ = 1 := fun rem ↦ by
      rw [Measure.map_apply (hψ_cont rem).measurable MeasurableSet.univ]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hq_ne_zero hq_ne_top⟩
  have hμ_mp : MeasurePreserving (monotheticRotation u) μParam μParam := by
    refine ⟨(continuous_monotheticRotation u).measurable, ?_⟩
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
    subst hq'
    have hmap_sum : μParam.map (monotheticRotation u) =
        (((q' + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ rem : Fin (q' + 1),
          (volume : Measure (UnitAddTorus (Fin d))).map (monotheticRotation u ∘ ψ rem) := by
      ext s hs
      simp only [μParam, Measure.map_apply (continuous_monotheticRotation u).measurable hs,
        smul_apply, measure_finset_sum_apply']
      congr 1
      refine Finset.sum_congr rfl fun rem _ ↦ ?_
      rw [Measure.map_apply (hψ_cont rem).measurable
          ((continuous_monotheticRotation u).measurable hs),
        Measure.map_apply ((continuous_monotheticRotation u).comp (hψ_cont rem)).measurable hs]
      rfl
    rw [hmap_sum]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun rem ↦
      (volume : Measure (UnitAddTorus (Fin d))).map (ψ rem)), add_comm]
    congr 1
    · have hlast : monotheticRotation u ∘ ψ (Fin.last q') = ψ 0 ∘ (barβ + ·) := by
        refine funext fun θ ↦ ?_
        simp only [Function.comp_apply, monotheticRotation_apply, ψ, Fin.val_last, Fin.val_zero,
          pow_zero, one_mul, hΦH_add, hΦH_barβ]
        change g * (g ^ q' * ΦH θ) = g ^ (q' + 1) * ΦH θ
        rw [← mul_assoc, ← pow_succ']
      rw [hlast, ← Measure.map_map (hψ_cont 0).measurable (measurable_const_add barβ),
        (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) barβ).map_eq]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine funext fun θ ↦ ?_
      simp only [Function.comp_apply, monotheticRotation_apply, ψ, Fin.val_castSucc, Fin.val_succ]
      change g * (g ^ i.1 * ΦH θ) = g ^ (i.1 + 1) * ΦH θ
      rw [← mul_assoc, ← pow_succ']
  have hμ_eq : TauCeti.haarProb (TauCeti.closedZpowers u) = μParam := by
    rw [← uniqueErgodicMeasure_monotheticRotation u]
    exact ((isUniquelyErgodic_monotheticRotation u).eq_uniqueErgodicMeasure hμ_mp hμ_prob).symm
  refine ⟨d, q, hq_pos, m, ψ, ?_⟩
  exact ⟨hψ_cont, hψ_eval, hψ_zero, hψ_surj, hμ_eq⟩

end CosetTorusDecomp

end Papers.arxiv_2508_18529

end
