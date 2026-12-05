module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.NullhomotopicSubgroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import Mathlib.GroupTheory.EckmannHilton
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Homotopy Map and Collar Construction for `𝒢^∞ / 𝒢^∞_0 ≃* π₃(G, 1)`

Auxiliary geometric/homotopic maps (`ballOfCube`, `boundaryTrivialToPiThree`,
`sphereCollarMapFun`, `contMDiff_closedBallToSphere_interior`) supporting the physical gauge
quotient isomorphism in Section 4.3 (`SciPostversion2__1_.tex:538-544`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

section HomotopyGroupQuotientMaps

open scoped unitInterval Topology.Homotopy

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]

/-- Conversion from the 3-cube `I^(Fin 3)` to `CompactSpace3 = D³`. -/
def ballOfCube : C(I^(Fin 3), CompactSpace3) :=
  ⟨fun y ↦ ((TauCeti.diskHomeomorphCube.{0} 3).symm y).down,
    continuous_uliftDown.comp (TauCeti.diskHomeomorphCube.{0} 3).symm.continuous⟩

theorem ballOfCube_apply (y : I^(Fin 3)) :
    ballOfCube y = ((TauCeti.diskHomeomorphCube.{0} 3).symm y).down := (rfl)

theorem norm_ballOfCube_eq_one_iff (y : I^(Fin 3)) :
    ‖(ballOfCube y : Space3)‖ = 1 ↔ y ∈ Cube.boundary (Fin 3) :=
  TauCeti.norm_down_diskHomeomorphCube_symm_eq_one_iff y

/-- Generalized loop `I^3 → G` attached to `g ∈ 𝒢^∞`. -/
def boundaryTrivialToGenLoop (g : boundaryTrivialGaugeSubgroup IG G) :
    Ω^ (Fin 3) G 1 :=
  ⟨(⟨g.1, g.1.contMDiff.continuous⟩ : C(CompactSpace3, G)).comp ballOfCube, fun y hy ↦ by
    change g.1 (ballOfCube y) = 1
    exact (mem_boundaryTrivialGaugeSubgroup_iff IG G g.1).mp g.2 _
      ((norm_ballOfCube_eq_one_iff y).mpr hy)⟩

theorem boundaryTrivialToGenLoop_apply (g : boundaryTrivialGaugeSubgroup IG G) (y : I^(Fin 3)) :
    (boundaryTrivialToGenLoop IG G g) y = g.1 (ballOfCube y) := (rfl)

theorem toSphere_boundaryTrivialToGenLoop_comp (g : boundaryTrivialGaugeSubgroup IG G)
    (x : CompactSpace3) :
    GenLoop.toSphere (boundaryTrivialToGenLoop IG G g) (TauCeti.closedBallToSphere 3 x) =
      g.1 x := by
  let y : I^(Fin 3) := TauCeti.diskHomeomorphCube.{0} 3 (ULift.up x)
  have hby : ballOfCube y = x :=
    congrArg ULift.down ((TauCeti.diskHomeomorphCube.{0} 3).symm_apply_apply (ULift.up x))
  have hcy : TauCeti.cubeToSphere 3 y = TauCeti.closedBallToSphere 3 x := by
    rw [TauCeti.cubeToSphere_apply]
    change TauCeti.closedBallToSphere 3 (ballOfCube y) = _; rw [hby]
  rw [← hcy, GenLoop.toSphere_cubeToSphere]
  change g.1 (ballOfCube y) = g.1 x; rw [hby]

private def genLoopPointwiseMul (p q : Ω^ (Fin 3) G 1) : Ω^ (Fin 3) G 1 :=
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  ⟨⟨fun y ↦ p y * q y, p.1.continuous.mul q.1.continuous⟩, fun y hy ↦ by
    change p y * q y = 1; rw [GenLoop.boundary p y hy, GenLoop.boundary q y hy, mul_one]⟩

private lemma genLoopPointwiseMul_homotopic {p p' q q' : Ω^ (Fin 3) G 1}
    (hp : GenLoop.Homotopic p p') (hq : GenLoop.Homotopic q q') :
    GenLoop.Homotopic (genLoopPointwiseMul IG G p q) (genLoopPointwiseMul IG G p' q') := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  obtain ⟨Hp⟩ := hp; obtain ⟨Hq⟩ := hq
  refine ⟨⟨⟨⟨fun z ↦ Hp z * Hq z, Hp.continuous.mul Hq.continuous⟩,
    fun y ↦ ?_, fun y ↦ ?_⟩, fun t y hy ↦ ?_⟩⟩
  · simp [Hp.apply_zero, Hq.apply_zero, genLoopPointwiseMul]
  · simp [Hp.apply_one, Hq.apply_one, genLoopPointwiseMul]
  · change Hp (t, y) * Hq (t, y) = genLoopPointwiseMul IG G p q y
    rw [Hp.eq_fst t hy, Hq.eq_fst t hy]; rfl

private def piThreePointwiseMul (a b : HomotopyGroup (Fin 3) G 1) : HomotopyGroup (Fin 3) G 1 :=
  Quotient.liftOn₂ a b (fun p q ↦ (⟦genLoopPointwiseMul IG G p q⟧ : HomotopyGroup (Fin 3) G 1))
    fun _ _ _ _ hp hq ↦ Quotient.sound (genLoopPointwiseMul_homotopic IG G hp hq)

private lemma piThreePointwiseMul_eq_mul (a b : HomotopyGroup (Fin 3) G 1) :
    piThreePointwiseMul IG G a b = a * b := by
  let i₀ : Fin 3 := 0
  have hunital1 :
      EckmannHilton.IsUnital (piThreePointwiseMul IG G) (1 : HomotopyGroup (Fin 3) G 1) :=
    { left_id := fun x ↦ by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x; rw [HomotopyGroup.one_def]
        exact Quotient.sound (by
          rw [show genLoopPointwiseMul IG G GenLoop.const p = p from
            GenLoop.ext _ _ fun y ↦ one_mul (p y)])
      right_id := fun x ↦ by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x; rw [HomotopyGroup.one_def]
        exact Quotient.sound (by
          rw [show genLoopPointwiseMul IG G p GenLoop.const = p from
            GenLoop.ext _ _ fun y ↦ mul_one (p y)]) }
  have hdistrib (a b c d : HomotopyGroup (Fin 3) G 1) :
      piThreePointwiseMul IG G (a * b) (c * d) =
        piThreePointwiseMul IG G a c * piThreePointwiseMul IG G b d := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a; obtain ⟨q, rfl⟩ := Quotient.exists_rep b
    obtain ⟨r, rfl⟩ := Quotient.exists_rep c; obtain ⟨s, rfl⟩ := Quotient.exists_rep d
    let mk : Ω^ (Fin 3) G 1 → HomotopyGroup (Fin 3) G 1 := fun l ↦ ⟦l⟧
    have hpq : mk p * mk q = mk (GenLoop.transAt i₀ q p) := HomotopyGroup.mul_spec
    have hrs : mk r * mk s = mk (GenLoop.transAt i₀ s r) := HomotopyGroup.mul_spec
    have hprqs : mk (genLoopPointwiseMul IG G p r) * mk (genLoopPointwiseMul IG G q s) =
        mk (GenLoop.transAt i₀ (genLoopPointwiseMul IG G q s)
          (genLoopPointwiseMul IG G p r)) := HomotopyGroup.mul_spec
    change piThreePointwiseMul IG G (mk p * mk q) (mk r * mk s) =
      piThreePointwiseMul IG G (mk p) (mk r) * piThreePointwiseMul IG G (mk q) (mk s)
    rw [hpq, hrs]
    change mk (genLoopPointwiseMul IG G (GenLoop.transAt i₀ q p) (GenLoop.transAt i₀ s r)) =
      mk (genLoopPointwiseMul IG G p r) * mk (genLoopPointwiseMul IG G q s)
    rw [hprqs]; apply Quotient.sound
    suffices heq : genLoopPointwiseMul IG G (GenLoop.transAt i₀ q p) (GenLoop.transAt i₀ s r) =
        GenLoop.transAt i₀ (genLoopPointwiseMul IG G q s) (genLoopPointwiseMul IG G p r) by
      rw [heq]
    refine GenLoop.ext _ _ fun y ↦ ?_
    change (GenLoop.transAt i₀ q p y) * (GenLoop.transAt i₀ s r y) =
      GenLoop.transAt i₀ (genLoopPointwiseMul IG G q s) (genLoopPointwiseMul IG G p r) y
    by_cases hy : (y i₀ : ℝ) ≤ 1 / 2
    · let a₀ : I := ⟨2 * y i₀, unitInterval.mul_pos_mem_iff zero_lt_two |>.2 ⟨(y i₀).2.1, hy⟩⟩
      rw [GenLoop.transAt_apply_of_le i₀ q p hy (a := a₀) rfl,
        GenLoop.transAt_apply_of_le i₀ s r hy (a := a₀) rfl,
        GenLoop.transAt_apply_of_le i₀ _ _ hy (a := a₀) rfl]; rfl
    · have hlt : 1 / 2 < (y i₀ : ℝ) := lt_of_not_ge hy
      let a₁ : I := ⟨2 * y i₀ - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hlt.le, (y i₀).2.2⟩⟩
      rw [GenLoop.transAt_apply_of_lt i₀ q p hlt (a := a₁) rfl,
        GenLoop.transAt_apply_of_lt i₀ s r hlt (a := a₁) rfl,
        GenLoop.transAt_apply_of_lt i₀ _ _ hlt (a := a₁) rfl]; rfl
  exact congrFun₂ (EckmannHilton.mul hunital1 EckmannHilton.MulOneClass.isUnital hdistrib) a b

/-- Canonical homomorphism `𝒢^∞ →* π_3(G, 1)`. -/
def boundaryTrivialToPiThree :
    boundaryTrivialGaugeSubgroup IG G →* HomotopyGroup (Fin 3) G 1 where
  toFun g := ⟦boundaryTrivialToGenLoop IG G g⟧
  map_one' := by
    rw [HomotopyGroup.one_def]
    exact Quotient.sound (by
      rw [show boundaryTrivialToGenLoop IG G 1 = GenLoop.const from GenLoop.ext _ _ fun _ ↦ rfl])
  map_mul' g h := by
    let mk : Ω^ (Fin 3) G 1 → HomotopyGroup (Fin 3) G 1 := fun l ↦ ⟦l⟧
    have heq : boundaryTrivialToGenLoop IG G (g * h) =
        genLoopPointwiseMul IG G (boundaryTrivialToGenLoop IG G g)
          (boundaryTrivialToGenLoop IG G h) := GenLoop.ext _ _ fun _ ↦ rfl
    change mk (boundaryTrivialToGenLoop IG G (g * h)) =
      mk (boundaryTrivialToGenLoop IG G g) * mk (boundaryTrivialToGenLoop IG G h)
    rw [heq, ← piThreePointwiseMul_eq_mul IG G]; rfl

theorem boundaryTrivialToPiThree_def (g : boundaryTrivialGaugeSubgroup IG G) :
    boundaryTrivialToPiThree IG G g = ⟦boundaryTrivialToGenLoop IG G g⟧ := (rfl)

@[simp]
theorem boundaryTrivialToPiThree_apply (g : boundaryTrivialGaugeSubgroup IG G) :
    boundaryTrivialToPiThree IG G g = ⟦boundaryTrivialToGenLoop IG G g⟧ := (rfl)

/-- Height coordinate deformation used to build a collar neighborhood around the north pole of
`S³`. -/
def sphereCollarHeight (t : I) (h : ℝ) : ℝ :=
  (1 - (t : ℝ)) * h + (t : ℝ) * min 1 ((4 / 3 : ℝ) * (h + 1) - 1)

private lemma sphereCollarHeight_mem_Icc {t : I} {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    sphereCollarHeight t h ∈ Icc (-1 : ℝ) 1 := by
  have ht0 := t.2.1; have ht1 := t.2.2
  have hm1 : -1 ≤ min (1 : ℝ) ((4 / 3 : ℝ) * (h + 1) - 1) :=
    le_min (by norm_num) (by linarith [hh.1])
  have hm2 : min (1 : ℝ) ((4 / 3 : ℝ) * (h + 1) - 1) ≤ 1 := min_le_left _ _
  dsimp [sphereCollarHeight]; constructor <;> nlinarith [hh.1, hh.2]

theorem sphereCollarHeight_eq_one {t : I} {h : ℝ} (hh : 1 / 2 ≤ h) :
    sphereCollarHeight t h = (1 - (t : ℝ)) * h + t := by
  dsimp [sphereCollarHeight]; rw [min_eq_left (by linarith), mul_one]

private lemma sphereCollarHeight_neg_one (t : I) : sphereCollarHeight t (-1) = -1 := by
  have hmin : min (1 : ℝ) ((4 / 3 : ℝ) * ((-1 : ℝ) + 1) - 1) = -1 := by norm_num
  dsimp [sphereCollarHeight]; rw [hmin]; ring

/-- Collar deformation map `I × S³ → ℝ⁴` collapsing an upper cap to the north pole. -/
def sphereCollarMapFun (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  let h : ℝ := (p.2 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
  let h' : ℝ := sphereCollarHeight p.1 h
  let s : ℝ := if -1 < h ∧ h < 1 then Real.sqrt ((1 - h' ^ 2) / (1 - h ^ 2)) else 0
  WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 ↦ s * (p.2 : EuclideanSpace ℝ (Fin 4)) i.castSucc) h')

theorem sphereCollarMapFun_def (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCollarMapFun p =
      let h : ℝ := (p.2 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
      let h' : ℝ := sphereCollarHeight p.1 h
      let s : ℝ := if -1 < h ∧ h < 1 then Real.sqrt ((1 - h' ^ 2) / (1 - h ^ 2)) else 0
      WithLp.toLp 2
        (Fin.snoc (fun i : Fin 3 ↦ s * (p.2 : EuclideanSpace ℝ (Fin 4)) i.castSucc) h') :=
  (rfl)

theorem norm_sphereCollarMapFun (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖sphereCollarMapFun p‖ = 1 := by
  let y : EuclideanSpace ℝ (Fin 4) := p.2
  have hy1 : ‖y‖ = 1 := norm_eq_of_mem_sphere p.2
  have hy2 : ∑ i : Fin 3, y i.castSucc ^ 2 + y (Fin.last 3) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq y
    rw [Fin.sum_univ_castSucc, hy1, one_pow] at h; exact h.symm
  have h_mem : y (Fin.last 3) ∈ Icc (-1 : ℝ) 1 := abs_le.mp <| by
    simpa [hy1] using PiLp.norm_apply_le (p := 2) y (Fin.last 3)
  have h'_mem := sphereCollarHeight_mem_Icc (t := p.1) h_mem
  have h1mh' : 0 ≤ 1 - sphereCollarHeight p.1 (y (Fin.last 3)) ^ 2 := by
    nlinarith [h'_mem.1, h'_mem.2]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  by_cases hh : -1 < y (Fin.last 3) ∧ y (Fin.last 3) < 1
  · have h1mh : 0 < 1 - y (Fin.last 3) ^ 2 := by nlinarith [hh.1, hh.2]
    have hsum_horiz : ∑ i : Fin 3, y i.castSucc ^ 2 = 1 - y (Fin.last 3) ^ 2 := by linarith
    simp only [sphereCollarMapFun, y, hh, and_self, ↓reduceIte, PiLp.toLp_apply,
      Fin.snoc_castSucc, Fin.snoc_last, mul_pow, ← Finset.mul_sum, hsum_horiz]
    rw [Real.sq_sqrt (div_nonneg h1mh' h1mh.le), div_mul_cancel₀ _ h1mh.ne']; ring
  · have h_abs_eq : y (Fin.last 3) = 1 ∨ y (Fin.last 3) = -1 := by
      rw [not_and_or, not_lt, not_lt] at hh
      exact hh.elim (fun hle ↦ Or.inr (le_antisymm hle h_mem.1))
        (fun hge ↦ Or.inl (le_antisymm h_mem.2 hge))
    have hh'sq : sphereCollarHeight p.1 (y (Fin.last 3)) ^ 2 = 1 := by
      rcases h_abs_eq with hh1 | hhm1
      · rw [sphereCollarHeight_eq_one (by rw [hh1]; norm_num), hh1]; norm_num
      · rw [hhm1, sphereCollarHeight_neg_one]; norm_num
    simp only [sphereCollarMapFun, y, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, hh,
      ↓reduceIte, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    exact hh'sq

theorem sphereCollarMapFun_zero (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCollarMapFun (0, y) = (y : EuclideanSpace ℝ (Fin 4)) := by
  ext i
  have h_mem := abs_le.mp <| by
    simpa [norm_eq_of_mem_sphere] using
      PiLp.norm_apply_le (p := 2) (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
  by_cases hh : -1 < (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) ∧
      (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) < 1
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change (sphereCollarMapFun (0, y)) (Fin.last 3) = _
      simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_last, sphereCollarHeight]; simp
    · have h1mh : 0 < 1 - (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) ^ 2 := by
        nlinarith [hh.1, hh.2]
      have hsc0 : sphereCollarHeight 0 ((y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)) =
          (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) := by simp [sphereCollarHeight]
      simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_castSucc]
      rw [ite_eq_left_iff.mpr fun hbad ↦ absurd hh hbad, hsc0, div_self h1mh.ne',
        Real.sqrt_one, one_mul]
  · rw [not_and_or, not_lt, not_lt] at hh
    rcases hh with hm1 | h1
    · have hym1 : (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) = -1 := le_antisymm hm1 h_mem.1
      have hy_sum : ∑ j : Fin 3, (y : EuclideanSpace ℝ (Fin 4)) j.castSucc ^ 2 = 0 := by
        have hsq := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin 4))
        rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere y, one_pow, hym1] at hsq; linarith
      have hy_horiz (j : Fin 3) : (y : EuclideanSpace ℝ (Fin 4)) j.castSucc = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hy_sum j (Finset.mem_univ _)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change (sphereCollarMapFun (0, y)) (Fin.last 3) = _
        simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_last, hym1,
          sphereCollarHeight_neg_one]
      · simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_castSucc, hy_horiz j, mul_zero]
    · have hy1 : (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) = 1 := le_antisymm h_mem.2 h1
      obtain rfl : y = TauCeti.sphereNorthPole 3 := TauCeti.eq_sphereNorthPole_iff.mpr hy1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change (sphereCollarMapFun (0, TauCeti.sphereNorthPole 3)) (Fin.last 3) = _
        simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_last,
          TauCeti.coe_sphereNorthPole, PiLp.single_apply, ↓reduceIte, sphereCollarHeight]; norm_num
      · simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_castSucc,
          TauCeti.coe_sphereNorthPole, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte,
          mul_zero]

theorem sphereCollarMapFun_last (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCollarMapFun p (Fin.last 3) =
      sphereCollarHeight p.1 ((p.2 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)) := by
  simp only [sphereCollarMapFun, PiLp.toLp_apply]; exact Fin.snoc_last _ _

private lemma continuousAt_sphereCollar_pole (t₀ : I)
    {y₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hy₀ : (y₀ : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) = s) :
    ContinuousAt sphereCollarMapFun (t₀, y₀) := by
  let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun y ↦ (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
  have hh'_cont : Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      sphereCollarHeight p.1 (h p.2)) := by dsimp [sphereCollarHeight]; fun_prop
  have hlast (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      sphereCollarMapFun p (Fin.last 3) = sphereCollarHeight p.1 (h p.2) :=
    sphereCollarMapFun_last p
  let pole : EuclideanSpace ℝ (Fin 4) := s • (TauCeti.sphereNorthPole 3 : EuclideanSpace ℝ (Fin 4))
  have hval_h' : sphereCollarHeight t₀ (h y₀) = s := by
    rcases hs with rfl | rfl
    · rw [show h y₀ = 1 from hy₀, sphereCollarHeight_eq_one (by norm_num)]; ring
    · rw [show h y₀ = -1 from hy₀, sphereCollarHeight_neg_one]
  have h_val_at : sphereCollarMapFun (t₀, y₀) = pole := by
    have hnot : ¬(-1 < (y₀ : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) ∧
        (y₀ : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) < 1) := by
      rw [hy₀]; rcases hs with rfl | rfl <;> norm_num
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_last, pole, PiLp.smul_apply,
        smul_eq_mul, coe_sphereNorthPole, PiLp.single_apply, ↓reduceIte, mul_one]
      exact hval_h'
    · simp only [sphereCollarMapFun, PiLp.toLp_apply, Fin.snoc_castSucc, pole, PiLp.smul_apply,
        smul_eq_mul, coe_sphereNorthPole, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte,
        mul_zero, ite_eq_right_iff.mpr fun hbad ↦ absurd hbad hnot, zero_mul]
  have hpole_norm : ‖pole‖ = 1 := by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [norm_smul, Real.norm_eq_abs, hsabs, coe_sphereNorthPole, PiLp.norm_single, norm_one,
      mul_one]
  have hpole_inner (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ⟪sphereCollarMapFun p, pole⟫_ℝ = s * sphereCollarHeight p.1 (h p.2) := by
    simp only [pole, inner_smul_right, coe_sphereNorthPole, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, one_mul, hlast p]
  have hsq_expr (p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      dist (sphereCollarMapFun p) pole ^ 2 = 2 - 2 * (s * sphereCollarHeight p.1 (h p.2)) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sphereCollarMapFun, hpole_norm, hpole_inner]; ring
  have hsq_tend : Tendsto (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      dist (sphereCollarMapFun p) pole ^ 2) (𝓝 (t₀, y₀)) (𝓝 0) := by
    simp_rw [hsq_expr]
    have ht : Tendsto (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        2 - 2 * (s * sphereCollarHeight p.1 (h p.2)))
        (𝓝 (t₀, y₀)) (𝓝 (2 - 2 * (s * sphereCollarHeight t₀ (h y₀)))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.mul hh'_cont.continuousAt))
    have hs2 : 2 - 2 * (s * sphereCollarHeight t₀ (h y₀)) = 0 := by
      rw [hval_h']; rcases hs with rfl | rfl <;> norm_num
    rwa [hs2] at ht
  rw [ContinuousAt, h_val_at, tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using hsq_tend.sqrt

theorem continuous_sphereCollarMapFun : Continuous sphereCollarMapFun := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, y₀⟩
  let h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun y ↦ (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
  have hh_cont : Continuous h :=
    (EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val
  have hh'_cont : Continuous (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      sphereCollarHeight p.1 (h p.2)) := by dsimp [sphereCollarHeight]; fun_prop
  by_cases hy₀ : -1 < h y₀ ∧ h y₀ < 1
  · have hev : (fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 ↦
          Real.sqrt ((1 - sphereCollarHeight p.1 (h p.2) ^ 2) / (1 - h p.2 ^ 2)) *
            (p.2 : EuclideanSpace ℝ (Fin 4)) i.castSucc)
          (sphereCollarHeight p.1 (h p.2)))) =ᶠ[𝓝 (t₀, y₀)] sphereCollarMapFun := by
      filter_upwards [((isOpen_lt continuous_const (hh_cont.comp continuous_snd)).inter
        (isOpen_lt (hh_cont.comp continuous_snd) continuous_const)).mem_nhds hy₀] with p hp
      have hp' : -1 < (p.2 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) ∧
          (p.2 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) < 1 := hp
      dsimp only [h]
      change WithLp.toLp 2 _ = sphereCollarMapFun p
      simp only [sphereCollarMapFun, ite_eq_left_iff.mpr fun hbad ↦ absurd hp' hbad]
    refine ContinuousAt.congr ?_ hev
    have h1mh : 1 - h y₀ ^ 2 ≠ 0 := by nlinarith [hy₀.1, hy₀.2]
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
    · simpa only [Fin.snoc_last] using hh'_cont.continuousAt
    · simp only [Fin.snoc_castSucc]
      exact ((((continuousAt_const.sub (hh'_cont.continuousAt.pow 2)).div
        (continuousAt_const.sub ((hh_cont.comp continuous_snd).continuousAt.pow 2))
        h1mh)).sqrt).mul (((EuclideanSpace.proj j.castSucc).continuous.comp
          continuous_subtype_val).comp continuous_snd).continuousAt
  · have h_mem := abs_le.mp <| show |h y₀| ≤ 1 by
      simpa [h, norm_eq_of_mem_sphere] using
        PiLp.norm_apply_le (p := 2) (y₀ : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
    rw [not_and_or, not_lt, not_lt] at hy₀
    rcases hy₀ with hy₀m1 | hy₀1
    · exact continuousAt_sphereCollar_pole t₀ (-1) (Or.inr rfl) (le_antisymm hy₀m1 h_mem.1)
    · exact continuousAt_sphereCollar_pole t₀ 1 (Or.inl rfl) (le_antisymm h_mem.2 hy₀1)

theorem contMDiff_closedBallToSphere_interior :
    let V : TopologicalSpace.Opens CompactSpace3 :=
      ⟨{z : CompactSpace3 | ‖(z : Space3)‖ < 1},
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (fun z : V ↦ TauCeti.closedBallToSphere 3 z.1) := by
  intro V
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space3) ∞ (fun z : V ↦ (z.1 : Space3)) :=
    TauCeti.contMDiff_subtypeVal_closedBall.comp contMDiff_subtype_val
  let sqrtFn : Space3 → ℝ := fun x ↦ Real.sqrt (1 - ‖x‖ ^ 2)
  have hsq : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun z : V ↦ Real.sqrt (1 - ‖(z.1 : Space3)‖ ^ 2)) := fun z ↦ by
    have hz_lt : ‖(z.1 : Space3)‖ < 1 := z.2
    have h1mn : 1 - ‖(z.1 : Space3)‖ ^ 2 ≠ 0 := by
      have hsq_lt : ‖(z.1 : Space3)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z.1 : Space3)]
      linarith
    exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
      h1mn : ContDiffAt ℝ ∞ sqrtFn _).comp_contMDiffAt (f := fun w : V ↦ (w.1 : Space3)) (hval z)
  have hpi : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun z : V ↦ Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin 3 ↦ 2 * Real.sqrt (1 - ‖(z.1 : Space3)‖ ^ 2) * (z.1 : Space3) i)
        (2 * ‖(z.1 : Space3)‖ ^ 2 - 1)) := by
    rw [contMDiff_pi_module_iff]
    refine Fin.lastCases ?_ (fun j ↦ ?_)
    · simp only [Fin.snoc_last]
      exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).contMDiff.comp hval
    · simp only [Fin.snoc_castSucc]
      exact (contMDiff_const.mul hsq).mul ((EuclideanSpace.proj j).contDiff.contMDiff.comp hval)
  have hvec : ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : V ↦ (TauCeti.closedBallToSphere 3 z.1 : EuclideanSpace ℝ (Fin 4))) := by
    let eLp := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
    refine (eLp.contDiff.contMDiff.comp hpi).congr fun z ↦ ?_
    ext i
    change ((TauCeti.closedBallToSphere 3 z.1 : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ) i =
      (Fin.snoc (α := fun _ ↦ ℝ)
        (fun j ↦ 2 * Real.sqrt (1 - ‖(z.1 : Space3)‖ ^ 2) * (z.1 : Space3) j)
        (2 * ‖(z.1 : Space3)‖ ^ 2 - 1)) i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [TauCeti.closedBallToSphere_apply_last, Fin.snoc_last]
    · rw [TauCeti.closedBallToSphere_apply_castSucc, Fin.snoc_castSucc]
  exact ContMDiff.codRestrict_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
    hvec fun z ↦ (TauCeti.closedBallToSphere 3 z.1).2

end HomotopyGroupQuotientMaps

end Papers.arxiv_2502_16151
