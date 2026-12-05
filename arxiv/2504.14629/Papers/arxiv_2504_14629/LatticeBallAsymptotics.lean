module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "New geodesic lines in
   the Gromov-Hausdorff class lying in the cloud of the real line", arXiv:2504.14629,
   https://arxiv.org/abs/2504.14629. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integer Lattice Points in Dilated Euclidean Balls

This module formalizes the Euclidean space $\mathbb{R}^n$, its integer lattice $\mathbb{Z}^n$ with
the induced Euclidean metric, and the Kang–Sobolev lattice-point counting asymptotic formula
stated as Theorem 3 in Section 2.4 of Ivan N.
Mikhailov, *New geodesic lines in the Gromov-Hausdorff class lying in the cloud of the real line*
(`arXiv:2504.14629`):
$$N(t) = \mathrm{Vol}\,B_1(0) \cdot t^n (1 + o(1)), \qquad t \to \infty.$$

The proof derives the asymptotic directly from Mathlib's unit-partition lattice-point limit
`tendsto_card_div_pow_atTop_volume'` and Euclidean ball volume formulas
`EuclideanSpace.volume_closedBall` and `MeasureTheory.addHaar_closedBall_eq_addHaar_ball`.

## Main declarations

- `EuclidSpace`: canonical Euclidean space
  $\mathbb{R}^n = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,n)$.
- `IntLattice`, `IntLattice.ofPi`, `IntLattice.equivPiInt`: the integer lattice
  $\mathbb{Z}^n \subset \mathbb{R}^n$ equipped with the induced Euclidean metric.
- `latticeBallCard`, `latticeBallCard_eq_natCard_closedBall`, `latticeBallCard_eq_ncard_inter`:
  the count $N(t)$ of integer lattice points in the closed Euclidean ball
  $B_t(0) \subset \mathbb{R}^n$.
- `volumeReal_unitClosedBall_pos`, `latticeBallCard_div_pow_tendsto`,
  `latticeBallCard_asymptotic`: Theorem 3, proving
  positivity of $\mathrm{Vol}\,B_1(0)$ for $n \ge 1$, the ratio limit
  $N(t) / t^n \to \mathrm{Vol}\,B_1(0)$, and the asymptotic
  $N(t) = \mathrm{Vol}\,B_1(0) \cdot t^n (1 + o(1))$ as $t \to \infty$.

## Source correspondence

- `main.tex`, Subsection 2.4 (lines 266–269):
  `EuclidSpace`, `IntLattice`, `latticeBallCard`, `volumeReal_unitClosedBall_pos`,
  `latticeBallCard_div_pow_tendsto`, `latticeBallCard_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_14629

open Asymptotics Bornology Filter MeasureTheory Metric Set Submodule
open scoped ENNReal Pointwise Topology

/-- Euclidean $n$-space $\mathbb{R}^n$ equipped with the standard $\ell^2$ inner-product metric. -/
abbrev EuclidSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$ realized as the subspace of points in
`EuclidSpace n` with integer coordinates, inheriting the induced Euclidean metric. -/
def IntLattice (n : ℕ) : Type :=
  {x : EuclidSpace n // ∀ i : Fin n, ∃ k : ℤ, x.ofLp i = (k : ℝ)}

namespace IntLattice

/-- `IntLattice n` inherits `MetricSpace` as a subtype of `EuclidSpace n`. -/
instance instMetricSpace (n : ℕ) : MetricSpace (IntLattice n) :=
  Subtype.metricSpace

/-- Canonical embedding of `Fin n → ℤ` into `IntLattice n`. -/
def ofPi (n : ℕ) (z : Fin n → ℤ) : IntLattice n :=
  ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), fun i ↦ ⟨z i, rfl⟩⟩

/-- Equational unfolding of `IntLattice.ofPi`. -/
theorem ofPi_def (n : ℕ) (z : Fin n → ℤ) :
    ofPi n z = ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), fun i ↦ ⟨z i, rfl⟩⟩ :=
  rfl

@[simp, grind =]
theorem val_ofPi_ofLp (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    (ofPi n z).1.ofLp i = (z i : ℝ) :=
  rfl

/-- Origin $0 \in \mathbb{Z}^n$. -/
instance instZero (n : ℕ) : Zero (IntLattice n) :=
  ⟨⟨(0 : EuclidSpace n), fun _ ↦ ⟨0, by simp⟩⟩⟩

theorem val_zero (n : ℕ) : (0 : IntLattice n).1 = (0 : EuclidSpace n) :=
  rfl

/-- `IntLattice n` is inhabited by $0$. -/
instance instInhabited (n : ℕ) : Inhabited (IntLattice n) :=
  ⟨0⟩

/-- Canonical bijection between `Fin n → ℤ` and `IntLattice n`. -/
def equivPiInt (n : ℕ) : (Fin n → ℤ) ≃ IntLattice n where
  toFun := ofPi n
  invFun x i := (x.2 i).choose
  left_inv z := funext fun i ↦ Int.cast_injective (((ofPi n z).2 i).choose_spec.symm)
  right_inv x := Subtype.ext <| PiLp.ext fun i ↦ (x.2 i).choose_spec.symm

@[simp, grind =]
theorem equivPiInt_apply (n : ℕ) (z : Fin n → ℤ) : equivPiInt n z = ofPi n z :=
  rfl

/-- Addition of integer lattice vectors in `IntLattice n`. -/
instance instAdd (n : ℕ) : Add (IntLattice n) where
  add x y := ⟨x.1 + y.1, fun i ↦
    let ⟨kx, hkx⟩ := x.2 i
    let ⟨ky, hky⟩ := y.2 i
    ⟨kx + ky, by simp [hkx, hky]⟩⟩

/-- Negation of integer lattice vectors in `IntLattice n`. -/
instance instNeg (n : ℕ) : Neg (IntLattice n) where
  neg x := ⟨-x.1, fun i ↦
    let ⟨kx, hkx⟩ := x.2 i
    ⟨-kx, by simp [hkx]⟩⟩

/-- `AddCommGroup` structure on `IntLattice n` compatible with `EuclidSpace n`. -/
instance instAddCommGroup (n : ℕ) : AddCommGroup (IntLattice n) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul k x := ⟨k • x.1, fun i ↦
    let ⟨m, hm⟩ := x.2 i
    ⟨(k : ℤ) * m, by simp [hm]⟩⟩
  nsmul_zero x := Subtype.ext (zero_smul ℕ x.1)
  nsmul_succ k x := Subtype.ext (succ_nsmul x.1 k)
  zsmul z x := ⟨z • x.1, fun i ↦
    let ⟨m, hm⟩ := x.2 i
    ⟨z * m, by simp [hm]⟩⟩
  zsmul_zero' x := Subtype.ext (zero_smul ℤ x.1)
  zsmul_succ' k x := Subtype.ext (by
    change ((k + 1 : ℕ) : ℤ) • x.1 = (k : ℤ) • x.1 + x.1
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' k x := Subtype.ext (by
    change Int.negSucc k • x.1 = -(((k + 1 : ℕ) : ℤ) • x.1)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

@[simp]
theorem val_add (n : ℕ) (x y : IntLattice n) : (x + y).1 = x.1 + y.1 :=
  rfl

/-- Translation by a lattice vector $u \in \mathbb{Z}^n$ is an isometric equivalence of
`IntLattice n`. -/
def translateIsometryEquiv (n : ℕ) (u : IntLattice n) : IntLattice n ≃ᵢ IntLattice n where
  toEquiv := Equiv.addRight u
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (x.1 + u.1) (y.1 + u.1) = dist x.1 y.1
    exact dist_add_right x.1 y.1 u.1

@[simp]
theorem translateIsometryEquiv_apply (n : ℕ) (u x : IntLattice n) :
    translateIsometryEquiv n u x = x + u :=
  rfl

end IntLattice

/-- Number $N(t)$ of integer lattice points in the closed Euclidean ball $B_t(0) \subset
\mathbb{R}^n$ of radius $t$. -/
def latticeBallCard (n : ℕ) (t : ℝ) : ℕ :=
  Nat.card {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t}

/-- Equational unfolding of `latticeBallCard`. -/
theorem latticeBallCard_def (n : ℕ) (t : ℝ) :
    latticeBallCard n t =
      Nat.card {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t} :=
  rfl

/-- `latticeBallCard n t` equals `Nat.card (Metric.closedBall (0 : IntLattice n) t)`. -/
theorem latticeBallCard_eq_natCard_closedBall (n : ℕ) (t : ℝ) :
    latticeBallCard n t = Nat.card (Metric.closedBall (0 : IntLattice n) t) := by
  rw [latticeBallCard_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (IntLattice.equivPiInt n) fun z ↦ ?_)
  change dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t ↔
    dist (IntLattice.equivPiInt n z).1 (0 : IntLattice n).1 ≤ t
  rfl

private lemma exists_intLattice_of_mem_range {n : ℕ} {x : EuclidSpace n}
    (hx : x ∈ Set.range (Subtype.val : IntLattice n → EuclidSpace n)) :
    ∃ z : Fin n → ℤ, (IntLattice.ofPi n z).1 = x := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨(IntLattice.equivPiInt n).symm u,
    congrArg Subtype.val ((IntLattice.equivPiInt n).apply_symm_apply u)⟩

/-- `latticeBallCard n t` equals the `Set.ncard` of integer points in `Metric.closedBall 0 t`. -/
theorem latticeBallCard_eq_ncard_inter (n : ℕ) (t : ℝ) :
    latticeBallCard n t =
      (Metric.closedBall (0 : EuclidSpace n) t ∩
        Set.range (Subtype.val : IntLattice n → EuclidSpace n)).ncard := by
  rw [latticeBallCard_def, Set.ncard_def]
  let S₁ := {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t}
  let S₂ := ↑(Metric.closedBall (0 : EuclidSpace n) t ∩
    Set.range (Subtype.val : IntLattice n → EuclidSpace n))
  refine Nat.card_congr
    (Equiv.mk (α := S₁) (β := S₂)
      (fun z ↦ ⟨(IntLattice.ofPi n z.1).1,
        ⟨Metric.mem_closedBall.mpr z.2, ⟨IntLattice.ofPi n z.1, rfl⟩⟩⟩)
      (fun x ↦ ⟨(exists_intLattice_of_mem_range x.2.2).choose, by
        rw [(exists_intLattice_of_mem_range x.2.2).choose_spec]
        exact Metric.mem_closedBall.mp x.2.1⟩)
      (fun z ↦ Subtype.ext <| funext fun i ↦ by
        have hx : (IntLattice.ofPi n z.1).1 ∈
            Set.range (Subtype.val : IntLattice n → EuclidSpace n) :=
          ⟨IntLattice.ofPi n z.1, rfl⟩
        have h : (IntLattice.ofPi n (exists_intLattice_of_mem_range hx).choose).1 =
            (IntLattice.ofPi n z.1).1 :=
          (exists_intLattice_of_mem_range hx).choose_spec
        exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h) i))
      (fun x ↦ Subtype.ext (exists_intLattice_of_mem_range x.2.2).choose_spec))

private def unitEuclidBallPi (n : ℕ) : Set (Fin n → ℝ) :=
  (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclidSpace n) 1

private lemma isCompact_unitEuclidBallPi (n : ℕ) : IsCompact (unitEuclidBallPi n) := by
  let e : (Fin n → ℝ) ≃ₜ EuclidSpace n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toHomeomorph
  have hpre : unitEuclidBallPi n = e ⁻¹' Metric.closedBall (0 : EuclidSpace n) 1 := rfl
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_closedBall 0 1)

private lemma volume_frontier_closedBall_euclid (n : ℕ) :
    MeasureTheory.volume (frontier (Metric.closedBall (0 : EuclidSpace n) 1)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : Metric.closedBall (0 : EuclidSpace 0) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [huniv, frontier_univ, measure_empty]
  · have : NeZero n := ⟨hn.ne'⟩
    have hsub : frontier (Metric.closedBall (0 : EuclidSpace n) 1) ⊆
        Metric.closedBall (0 : EuclidSpace n) 1 \ Metric.ball (0 : EuclidSpace n) 1 := by
      rw [frontier, isClosed_closedBall.closure_eq]
      exact Set.sdiff_subset_sdiff_right
        (isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
    refine measure_mono_null hsub ?_
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne,
      MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : EuclidSpace n) 1,
      tsub_self]

private lemma volume_frontier_unitEuclidBallPi (n : ℕ) :
    MeasureTheory.volume (frontier (unitEuclidBallPi n)) = 0 := by
  let e : (Fin n → ℝ) ≃ₜ EuclidSpace n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toHomeomorph
  have hpre : frontier (unitEuclidBallPi n) =
      (WithLp.toLp 2) ⁻¹' frontier (Metric.closedBall (0 : EuclidSpace n) 1) :=
    (e.preimage_frontier (Metric.closedBall (0 : EuclidSpace n) 1)).symm
  rw [hpre, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_frontier.nullMeasurableSet, volume_frontier_closedBall_euclid n]

private lemma smul_unitEuclidBallPi_mono (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x • unitEuclidBallPi n ⊆ y • unitEuclidBallPi n := by
  have hy : 0 < y := hx.trans_le hxy
  intro z hz
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hx.ne'] at hz
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hy.ne']
  dsimp only [unitEuclidBallPi] at hz ⊢
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz ⊢
  have hvec : WithLp.toLp 2 (y⁻¹ • z) = (x / y) • WithLp.toLp 2 (x⁻¹ • z) := by
    ext i
    simp [div_eq_mul_inv]
    field_simp [hx.ne', hy.ne']
  rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg hx.le hy.le)]
  exact (mul_le_mul_of_nonneg_left hz (div_nonneg hx.le hy.le)).trans
    ((mul_one (x / y)).symm ▸ (div_le_one hy).mpr hxy)

private lemma exists_int_of_mem_span (n : ℕ) {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))) (i : Fin n) :
    ∃ k : ℤ, (k : ℝ) = v i := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.basisFun_apply, hij]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨kx, hkx⟩ := ihx
      obtain ⟨ky, hky⟩ := ihy
      exact ⟨kx + ky, by simp [hkx, hky]⟩
  | smul a x _ ihx =>
      obtain ⟨kx, hkx⟩ := ihx
      exact ⟨a * kx, by simp [zsmul_eq_mul, hkx]⟩

private lemma ofPi_mem_span (n : ℕ) (z : Fin n → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) := by
  have hfun : (fun i ↦ (z i : ℝ)) = ∑ i : Fin n, z i • Pi.basisFun ℝ (Fin n) i := by
    ext j
    simp [Pi.basisFun_apply, zsmul_eq_mul, Pi.single_apply]
  rw [hfun]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma natCard_unitEuclidBallPi_inter_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Nat.card ↑(unitEuclidBallPi n ∩
        t⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) : Set (Fin n → ℝ))) =
      latticeBallCard n t := by
  let L : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have hsmul : Nat.card ↑(unitEuclidBallPi n ∩ t⁻¹ • (L : Set (Fin n → ℝ))) =
      Nat.card ↑((t • unitEuclidBallPi n) ∩ (L : Set (Fin n → ℝ))) := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.smulRight ht.ne') fun v ↦ ?_)
    simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ ht.ne',
      ← Set.mem_inv_smul_set_iff₀ ht.ne']
  rw [hsmul, latticeBallCard_def]
  let S₁ := ↑((t • unitEuclidBallPi n) ∩ (L : Set (Fin n → ℝ)))
  let S₂ := {z : Fin n → ℤ // dist (IntLattice.ofPi n z).1 (0 : EuclidSpace n) ≤ t}
  refine Nat.card_congr
    (Equiv.mk (α := S₁) (β := S₂)
      (fun v ↦ ⟨fun i ↦ (exists_int_of_mem_span n v.2.2 i).choose, ?_⟩)
      (fun z ↦ ⟨fun i ↦ (z.1 i : ℝ), ⟨?_, ofPi_mem_span n z.1⟩⟩)
      (fun v ↦ Subtype.ext <| funext fun i ↦
        (exists_int_of_mem_span n v.2.2 i).choose_spec)
      (fun z ↦ Subtype.ext <| funext fun i ↦
        Int.cast_injective (exists_int_of_mem_span n (ofPi_mem_span n z.1) i).choose_spec))
  · have hv_eq : (IntLattice.ofPi n (fun i ↦ (exists_int_of_mem_span n v.2.2 i).choose)).1 =
        WithLp.toLp 2 v.1 := by
      ext i
      exact (exists_int_of_mem_span n v.2.2 i).choose_spec
    rw [hv_eq, dist_zero_right]
    have hv1 := v.2.1
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne'] at hv1
    dsimp only [unitEuclidBallPi] at hv1
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hv1
    have hvec : WithLp.toLp 2 (t⁻¹ • v.1) = t⁻¹ • WithLp.toLp 2 v.1 := by ext i; simp
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht, mul_one] at hv1
    exact hv1
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    dsimp only [unitEuclidBallPi]
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hvec : WithLp.toLp 2 (t⁻¹ • fun i ↦ (z.1 i : ℝ)) =
        t⁻¹ • (IntLattice.ofPi n z.1).1 := by
      ext i; simp [IntLattice.ofPi]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht, mul_one, ← dist_zero_right]
    exact z.2

/-- For $n \ge 1$, the volume of the Euclidean closed unit ball $B_1(0) \subset \mathbb{R}^n$ is
strictly positive. -/
theorem volumeReal_unitClosedBall_pos (n : ℕ) [NeZero n] :
    0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [measureReal_def, EuclideanSpace.volume_closedBall (Fin n) 0 1, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- Theorem 3 (`\label{theorem: integerpointsinunitball}`, ratio limit form): for any
$n \in \mathbb{N}$, $N(t) / t^n \to \mathrm{Vol}\,B_1(0)$ as $t \to \infty$. -/
theorem latticeBallCard_div_pow_tendsto (n : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ (latticeBallCard n t : ℝ) / t ^ n) Filter.atTop
      (nhds (MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1))) := by
  have hcomp := isCompact_unitEuclidBallPi n
  have hlim := tendsto_card_div_pow_atTop_volume' (unitEuclidBallPi n) hcomp.isBounded
    hcomp.isClosed.measurableSet (volume_frontier_unitEuclidBallPi n)
    (fun _ _ hx hxy ↦ smul_unitEuclidBallPi_mono n hx hxy)
  have hvol : MeasureTheory.volume.real (unitEuclidBallPi n) =
      MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1) := by
    dsimp only [unitEuclidBallPi]
    rw [measureReal_def, measureReal_def,
      (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
        measurableSet_closedBall.nullMeasurableSet]
  rw [hvol, Fintype.card_fin] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [natCard_unitEuclidBallPi_inter_eq n ht]

/-- Theorem 3 (`\label{theorem: integerpointsinunitball}`, $1 + o(1)$ asymptotic form): for
$n \ge 1$, $N(t) = \mathrm{Vol}\,B_1(0) \cdot t^n (1 + o(1))$ as $t \to \infty$. -/
theorem latticeBallCard_asymptotic (n : ℕ) [NeZero n] :
    ∃ o : ℝ → ℝ, Asymptotics.IsLittleO Filter.atTop o (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ t : ℝ in Filter.atTop,
        (latticeBallCard n t : ℝ) =
          MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1) * t ^ n *
            (1 + o t) := by
  set V : ℝ := MeasureTheory.volume.real (Metric.closedBall (0 : EuclidSpace n) 1)
  have hV : 0 < V := volumeReal_unitClosedBall_pos n
  refine ⟨fun t : ℝ ↦ (latticeBallCard n t : ℝ) / (V * t ^ n) - 1, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto'
      (by filter_upwards with t h1; exact absurd h1 one_ne_zero)]
    have hdiv : Filter.Tendsto (fun t : ℝ ↦ ((latticeBallCard n t : ℝ) / t ^ n) / V - 1)
        Filter.atTop (nhds (V / V - 1)) :=
      ((latticeBallCard_div_pow_tendsto n).div_const V).sub_const 1
    rw [div_self hV.ne', sub_self] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with t
    simp [div_div, mul_comm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hVt : V * t ^ n ≠ 0 := mul_ne_zero hV.ne' (pow_ne_zero n ht.ne')
    field_simp [hVt]
    ring

end Papers.arxiv_2504_14629
