module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.PadicManifold

import Mathlib.Analysis.Calculus.FDeriv.Congr
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Compact $p$-Adic Analytic Manifolds, Differential Forms, and the Serre Invariant

This module recalls the canonical $p$-adic analytic manifold, differential form, and volume
measure carriers from `PaperLib.NumberTheory.LocalField.PadicManifold` and formalizes
coordinate spheres, subball decompositions, $q$-adic rationals, and the Serre invariant for
Bradley and Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic analytic manifold*
(`arXiv:2511.20631`, `SerreNumber.tex`), under standard Lean axioms:

1. **Analytic structure groupoid, coordinate balls, and normalized product Haar measure**:
   `IsPadicAnalyticOn`, `analyticPregroupoid`, `analyticGroupoid`, `coordBall`, `haarProd`,
   `DisjointPolydisc`, `disjointPolydiscChart`, `NowhereVanishingAnalyticForm`, `pullbackTopForm`,
   `disjointPolydiscTopForm`, `AnalyticVolumeMeasure`, and `disjointPolydiscVolumeMeasure` are
   transparently recalled from `PaperLib.LocalField` (`PadicManifold`).
2. **Coordinate spheres and subball decomposition**: We define `coordSphere`
   ($S_m(a) = B_m(a) \setminus B_{m+1}(a)$), compute its volume $q^{-n(m+1)}(q^n - 1)$, and
   decompose $B_m(a)$ and $S_m(a)$ into pairwise disjoint subballs of depth $m + 1$ via a residue
   section `residueSection : 𝓀[K] → 𝒪[K]`.
3. **$q$-adic rationals and the Serre invariant (`Section 2`, line 258 & `Lemma \ref{Sphere}`)**:
   We define `IsQAdicRat` ($\mathbb{Z}[1/q] \subset \mathbb{R}$) and the canonical reduction
   `qRatMod : ZMod (q - 1)`, define `serreInvariant` for any `AnalyticVolumeMeasure` whose total
   volume is a $q$-adic rational, prove `serreInvariant_coordSphere_eq_zero` (`Lemma \ref{Sphere}`),
   and compute `serreInvariant_disjointPolydisc` ($i(r \cdot \mathcal{O}_K^n) = r \bmod (q - 1)$).

## Main declarations

* `Papers.arxiv_2511_20631.IsPadicAnalyticOn`, `Papers.arxiv_2511_20631.analyticGroupoid`,
  `Papers.arxiv_2511_20631.coordBall`, `Papers.arxiv_2511_20631.haarProd`,
  `Papers.arxiv_2511_20631.DisjointPolydisc`,
  `Papers.arxiv_2511_20631.NowhereVanishingAnalyticForm`,
  `Papers.arxiv_2511_20631.AnalyticVolumeMeasure`: transparent recalls of `PaperLib.LocalField`
  carriers.
* `Papers.arxiv_2511_20631.coordSphere`, `Papers.arxiv_2511_20631.haarProd_real_coordSphere`,
  `Papers.arxiv_2511_20631.coordBall_eq_iUnion_subballs`,
  `Papers.arxiv_2511_20631.coordSphere_eq_iUnion_subballs`: coordinate spheres and subball
  decompositions.
* `Papers.arxiv_2511_20631.IsQAdicRat`, `Papers.arxiv_2511_20631.qRatMod`,
  `Papers.arxiv_2511_20631.serreInvariant`,
  `Papers.arxiv_2511_20631.serreInvariant_coordSphere_eq_zero`,
  `Papers.arxiv_2511_20631.serreInvariant_disjointPolydisc`: $q$-adic rationals mod $q - 1$,
  coordinate sphere vanishing, and disjoint-polydisc Serre invariants.

## Source correspondence

* `SerreNumber.tex` (`arXiv:2511.20631`):
  - Section 2, lines 227–258: `IsPadicAnalyticOn`, `analyticGroupoid`,
    `DisjointPolydisc`, `serreInvariant`, `serreInvariant_disjointPolydisc`.
  - Section 2, lines 270–333: `NowhereVanishingAnalyticForm`, `AnalyticVolumeMeasure`.
  - Section 4.1, lines 468–479: `serreInvariant_coordSphere_eq_zero`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

/-! ### 1. Recall of Canonical `PaperLib.LocalField` Manifold, Polydisc, and Measure Carriers -/

section LocalFieldRecalls

/-- Locally $K$-analytic map on an open subset of `Fin n → K`. -/
abbrev IsPadicAnalyticOn := @LocalField.IsPadicAnalyticOn

/-- The pregroupoid of $p$-adic locally analytic maps on `Fin n → K`. -/
noncomputable abbrev analyticPregroupoid := @LocalField.analyticPregroupoid

/-- The structure groupoid of $p$-adic bi-analytic local homeomorphisms on `Fin n → K`. -/
noncomputable abbrev analyticGroupoid := @LocalField.analyticGroupoid

/-- The closed coordinate ball $B_m(a) = a + (\varpi^m \mathcal{O}_K)^n \subseteq K^n$. -/
abbrev coordBall := @LocalField.coordBall

/-- The canonical normalized product Haar measure on `Fin n → K`, giving unit mass to
$\mathcal{O}_K^n$. -/
noncomputable abbrev haarProd := @LocalField.haarProd

/-- The disjoint union $r \cdot \mathcal{O}_K^n = \mathrm{Fin}\ r \times (\mathrm{Fin}\ n \to
\mathcal{O}_K)$ of `r` copies of the unit polydisc $\mathcal{O}_K^n$. -/
abbrev DisjointPolydisc := @LocalField.DisjointPolydisc

/-- The open partial homeomorphism identifying the `i`-th copy of `DisjointPolydisc K r n` with
`coordBall K n 0 0`. -/
noncomputable abbrev disjointPolydiscChart := @LocalField.disjointPolydiscChart

/-- Charted space structure on `DisjointPolydisc K r n`. -/
noncomputable abbrev disjointPolydiscChartedSpace := @LocalField.disjointPolydiscChartedSpace

/-- `DisjointPolydisc K r n` is a $p$-adic analytic $n$-manifold. -/
abbrev disjointPolydisc_hasGroupoid := @LocalField.disjointPolydisc_hasGroupoid

/-- A nowhere vanishing analytic differential $n$-form $\omega$ on a $p$-adic analytic
$n$-manifold `X`. -/
abbrev NowhereVanishingAnalyticForm := @LocalField.NowhereVanishingAnalyticForm

/-- Pullback of a nowhere vanishing analytic $n$-form along an analytic isomorphism. -/
noncomputable abbrev pullbackTopForm := @LocalField.pullbackTopForm

/-- The canonical unit volume form $dx_1 \wedge \dots \wedge dx_n$ (`coeff = 1`) on
`DisjointPolydisc K r n`. -/
noncomputable abbrev disjointPolydiscTopForm := @LocalField.disjointPolydiscTopForm

/-- A glued Borel volume-form measure $\mu_\omega$ induced by a nowhere vanishing analytic
$n$-form $\omega$. -/
abbrev AnalyticVolumeMeasure := @LocalField.AnalyticVolumeMeasure

/-- The canonical glued Borel volume measure on `DisjointPolydisc K r n`. -/
noncomputable abbrev disjointPolydiscVolumeMeasure := @LocalField.disjointPolydiscVolumeMeasure

section BasicAPI

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem isPadicAnalyticOn_def (n : ℕ) (f : (Fin n → K) → (Fin n → K))
    (s : Set (Fin n → K)) :
    IsPadicAnalyticOn K n f s =
      (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
       AnalyticOnNhd K f s) :=
  LocalField.isPadicAnalyticOn_def K n f s

theorem isPadicAnalyticOn_iff (n : ℕ) (f : (Fin n → K) → (Fin n → K))
    (s : Set (Fin n → K)) :
    IsPadicAnalyticOn K n f s ↔
      (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
       AnalyticOnNhd K f s) :=
  LocalField.isPadicAnalyticOn_iff K n f s

/-- The identity map is $p$-adic analytic on `Set.univ`. -/
theorem isPadicAnalyticOn_id (n : ℕ) :
    IsPadicAnalyticOn K n id (Set.univ : Set (Fin n → K)) :=
  LocalField.isPadicAnalyticOn_id K n

/-- Every diagonal affine map `z ↦ a + c • z` is $p$-adic analytic on `Set.univ`. -/
theorem isPadicAnalyticOn_affine (n : ℕ) (a : Fin n → K) (c : K) :
    IsPadicAnalyticOn K n (fun z : Fin n → K ↦ fun j ↦ a j + c * z j) Set.univ :=
  LocalField.isPadicAnalyticOn_affine K n a c

theorem isOpen_normed_of_isOpen {n : ℕ} {s : Set (Fin n → K)}
    (hs : @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ ‹TopologicalSpace K›)) s) :
    @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ (TauCeti.normalizedNontriviallyNormedField K).toUniformSpace.toTopologicalSpace))
      s :=
  (congrArg (fun τ : TopologicalSpace K ↦
    @IsOpen (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ τ)) s)
    (TauCeti.normalizedNormedField_topology_eq K)).mpr hs

theorem nhds_normed_eq {n : ℕ} (z : Fin n → K) :
    @nhds (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ (TauCeti.normalizedNontriviallyNormedField K).toUniformSpace.toTopologicalSpace))
      z =
    @nhds (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ ‹TopologicalSpace K›)) z :=
  congrArg (fun τ : TopologicalSpace K ↦
    @nhds (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ τ)) z)
    (TauCeti.normalizedNormedField_topology_eq K)

theorem fderiv_eq_of_eventuallyEq_normed {n : ℕ}
    {f g : (Fin n → K) → (Fin n → K)} {z : Fin n → K}
    (h : f =ᶠ[@nhds (Fin n → K) (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ ‹TopologicalSpace K›)) z] g) :
    @fderiv K (TauCeti.normalizedNontriviallyNormedField K) (Fin n → K) _ _ _
      (Fin n → K) _ _ _ f z =
      @fderiv K (TauCeti.normalizedNontriviallyNormedField K) (Fin n → K) _ _ _
        (Fin n → K) _ _ _ g z := by
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  rw [← nhds_normed_eq K z] at h
  convert @Filter.EventuallyEq.fderiv_eq K _ (Fin n → K) _ _
    (@Pi.topologicalSpace (Fin n) (fun _ ↦ K)
      (fun _ ↦ (TauCeti.normalizedNontriviallyNormedField K).toUniformSpace.toTopologicalSpace))
    (Fin n → K) _ _ _ g f z h using 2 <;>
    exact congrArg (fun τ : TopologicalSpace K ↦
      @Pi.topologicalSpace (Fin n) (fun _ ↦ K) (fun _ ↦ τ))
      (TauCeti.normalizedNormedField_topology_eq K).symm

/-- Every open partial homeomorphism in `analyticGroupoid K n` has $p$-adic analytic forward and
inverse maps on its source and target. -/
theorem mem_analyticGroupoid_iff {n : ℕ} {e : OpenPartialHomeomorph (Fin n → K) (Fin n → K)} :
    e ∈ analyticGroupoid K n ↔
      IsPadicAnalyticOn K n e e.source ∧ IsPadicAnalyticOn K n e.symm e.target :=
  LocalField.mem_analyticGroupoid_iff K

theorem coordBall_def (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m = {x : Fin n → K | ∀ i : Fin n, x i - a i ∈ UnitaryDoubling.valBall K m} :=
  LocalField.coordBall_def K n a m

theorem mem_coordBall_iff {n : ℕ} {a x : Fin n → K} {m : ℤ} :
    x ∈ coordBall K n a m ↔ ∀ i : Fin n, x i - a i ∈ UnitaryDoubling.valBall K m :=
  LocalField.mem_coordBall_iff K

/-- The center `a` lies in `coordBall K n a m`. -/
theorem self_mem_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) : a ∈ coordBall K n a m := by
  rw [mem_coordBall_iff]
  intro i
  rw [sub_self]
  exact UnitaryDoubling.zero_mem_valBall m

/-- `coordBall K n a m` is the product box
`Set.pi Set.univ (fun i ↦ a i +ᵥ UnitaryDoubling.valBall K m)`. -/
theorem coordBall_eq_pi (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m =
      Set.pi Set.univ (fun i : Fin n ↦ a i +ᵥ UnitaryDoubling.valBall K m) := by
  ext x
  simp only [mem_coordBall_iff, Set.mem_pi, mem_univ, forall_true_left, mem_vadd_set,
    vadd_eq_add]
  refine ⟨fun hx i ↦ ⟨x i - a i, hx i, add_sub_cancel _ _⟩, fun hx i ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx i
  simpa [← hxy] using hy

/-- `coordBall K n a m` is the translate
`a +ᵥ Set.pi Set.univ (fun _ ↦ UnitaryDoubling.valBall K m)`. -/
theorem coordBall_eq_vadd_pi (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordBall K n a m =
      a +ᵥ Set.pi Set.univ (fun _ : Fin n ↦ UnitaryDoubling.valBall K m) := by
  ext x
  simp only [mem_coordBall_iff, mem_vadd_set, Set.mem_pi, mem_univ, forall_true_left, vadd_eq_add]
  refine ⟨fun hx ↦ ⟨fun i ↦ x i - a i, hx, funext fun i ↦ add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩ i
  simpa using hy i

/-- The coordinate ball `coordBall K n 0 0` is the unit polydisc $\mathcal{O}_K^n$. -/
theorem coordBall_zero_zero (n : ℕ) :
    coordBall K n 0 0 = {x : Fin n → K | ∀ i : Fin n, x i ∈ (𝒪[K] : Set K)} :=
  LocalField.coordBall_zero_zero K n

/-- Coordinate balls shrink as the valuation depth `m` increases. -/
theorem coordBall_antitone (n : ℕ) (a : Fin n → K) : Antitone (coordBall K n a) :=
  fun _ _ hmn _ hx i ↦ LocalField.valBall_antitone hmn ((mem_coordBall_iff K).mp hx i)

/-- Coordinate balls are open and closed in `Fin n → K`. -/
theorem isClopen_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) :
    IsClopen (coordBall K n a m) :=
  LocalField.isClopen_coordBall K n a m

/-- Coordinate balls are measurable in `Fin n → K`. -/
theorem measurableSet_coordBall [MeasurableSpace K] [BorelSpace K] (n : ℕ) (a : Fin n → K)
    (m : ℤ) : MeasurableSet (coordBall K n a m) :=
  (isClopen_coordBall K n a m).isOpen.measurableSet

section Haar

variable [MeasurableSpace K] [BorelSpace K]

theorem haarProd_def (n : ℕ) :
    haarProd K n = Measure.pi (fun _ : Fin n ↦ UnitaryDoubling.localFieldAddHaar K) :=
  LocalField.haarProd_def K n

/-- **Volume of a coordinate ball in $K^n$:** $\mu_{K^n}(B_m(a)) = q^{-n m}$. -/
theorem haarProd_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) :
    haarProd K n (coordBall K n a m) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ)) ^ n :=
  LocalField.haarProd_coordBall K n a m

/-- `haarProd K n` gives mass `1` to the unit polydisc $\mathcal{O}_K^n$. -/
theorem haarProd_coordBall_zero_zero (n : ℕ) :
    haarProd K n (coordBall K n 0 0) = 1 :=
  LocalField.haarProd_coordBall_zero_zero K n

/-- Real-valued volume of a coordinate ball in $K^n$: $\mu_{K^n}(B_m(a)) = q^{-nm}$. -/
theorem haarProd_real_coordBall (n : ℕ) (a : Fin n → K) (m : ℤ) :
    (haarProd K n).real (coordBall K n a m) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * m) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Measure.real, haarProd_coordBall, ENNReal.toReal_pow]
  have h1 : (((Nat.card 𝓀[K] : ℝ≥0∞) ^ (-m : ℤ)).toReal) = (Nat.card 𝓀[K] : ℝ) ^ (-m : ℤ) := by
    rw [show (Nat.card 𝓀[K] : ℝ≥0∞) = ((Nat.card 𝓀[K] : ℝ≥0) : ℝ≥0∞) from rfl,
      ← ENNReal.coe_zpow hq0, ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [h1, ← zpow_natCast, ← zpow_mul]
  ring_nf

end Haar

theorem disjointPolydiscChart_apply (r n : ℕ) (i : Fin r) (p : DisjointPolydisc K r n)
    (j : Fin n) :
    disjointPolydiscChart K r n i p j = (p.2 j : K) :=
  LocalField.disjointPolydiscChart_apply K r n i p j

theorem disjointPolydiscChart_symm_fst (r n : ℕ) (i : Fin r) (x : Fin n → K) :
    ((disjointPolydiscChart K r n i).symm x).1 = i :=
  LocalField.disjointPolydiscChart_symm_fst K r n i x

theorem disjointPolydiscChart_symm_snd_of_mem (r n : ℕ) (i : Fin r) {x : Fin n → K}
    (hx : x ∈ coordBall K n 0 0) (j : Fin n) :
    (((disjointPolydiscChart K r n i).symm x).2 j : K) = x j :=
  LocalField.disjointPolydiscChart_symm_snd_of_mem K r n i hx j

theorem disjointPolydiscChart_source (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).source = {p : DisjointPolydisc K r n | p.1 = i} :=
  LocalField.disjointPolydiscChart_source K r n i

theorem disjointPolydiscChart_target (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).target = coordBall K n 0 0 :=
  LocalField.disjointPolydiscChart_target K r n i

theorem disjointPolydiscTopForm_coeff (r n : ℕ)
    (e : OpenPartialHomeomorph (DisjointPolydisc K r n) (Fin n → K)) (z : Fin n → K) :
    @LocalField.NowhereVanishingAnalyticForm.coeff K _ _ _ _ n (DisjointPolydisc K r n) _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) e z = 1 :=
  let _ := LocalField.disjointPolydiscChartedSpace K r n
  let _ := LocalField.disjointPolydisc_hasGroupoid K r n
  LocalField.disjointPolydiscTopForm_coeff K r n e z

theorem continuous_disjointPolydiscChart_symm (r n : ℕ) (i : Fin r) :
    Continuous (disjointPolydiscChart K r n i).symm :=
  LocalField.continuous_disjointPolydiscChart_symm K r n i

theorem measurable_disjointPolydiscChart_symm [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) (i : Fin r) :
    Measurable (disjointPolydiscChart K r n i).symm :=
  LocalField.measurable_disjointPolydiscChart_symm K r n i

theorem disjointPolydiscVolumeMeasure_measure_eq [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    (@LocalField.AnalyticVolumeMeasure.measure K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)) =
      Measure.sum fun i : Fin r ↦
        Measure.map (disjointPolydiscChart K r n i).symm
          ((haarProd K n).restrict (coordBall K n 0 0)) :=
  let _ := LocalField.disjointPolydiscChartedSpace K r n
  let _ := LocalField.disjointPolydisc_hasGroupoid K r n
  LocalField.disjointPolydiscVolumeMeasure_measure K r n

theorem disjointPolydiscVolumeMeasure_measure_univ [MeasurableSpace K] [BorelSpace K] (r n : ℕ) :
    (@LocalField.AnalyticVolumeMeasure.measure K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)) Set.univ =
      (r : ℝ≥0∞) :=
  let _ := LocalField.disjointPolydiscChartedSpace K r n
  let _ := LocalField.disjointPolydisc_hasGroupoid K r n
  LocalField.disjointPolydiscVolumeMeasure_measure_univ K r n

theorem disjointPolydiscVolumeMeasure_measure_real_univ [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) :
    (@LocalField.AnalyticVolumeMeasure.measure K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)).real Set.univ =
      (r : ℝ) :=
  let _ := LocalField.disjointPolydiscChartedSpace K r n
  let _ := LocalField.disjointPolydisc_hasGroupoid K r n
  LocalField.disjointPolydiscVolumeMeasure_measure_real_univ K r n

end BasicAPI

end LocalFieldRecalls

/-! ### 2. Coordinate Spheres and Disjoint Subball Decomposition -/

section CoordinateSpheresAndSubballs

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The coordinate sphere $S_m(a) = B_m(a) \setminus B_{m+1}(a) \subseteq K^n$. -/
def coordSphere (n : ℕ) (a : Fin n → K) (m : ℤ) : Set (Fin n → K) :=
  coordBall K n a m \ coordBall K n a (m + 1)

theorem coordSphere_def (n : ℕ) (a : Fin n → K) (m : ℤ) :
    coordSphere K n a m = coordBall K n a m \ coordBall K n a (m + 1) := by
  unfold coordSphere
  rfl

@[simp, grind =]
theorem mem_coordSphere_iff {n : ℕ} {a x : Fin n → K} {m : ℤ} :
    x ∈ coordSphere K n a m ↔
      x ∈ coordBall K n a m ∧ x ∉ coordBall K n a (m + 1) := by
  unfold coordSphere
  rfl

/-- For `n ≥ 1`, `coordBall K n a (m + 1)` is a proper subset of `coordBall K n a m`, so
`coordSphere K n a m` is nonempty. -/
theorem nonempty_coordSphere {n : ℕ} (hn : 1 ≤ n) (a : Fin n → K) (m : ℤ) :
    (coordSphere K n a m).Nonempty := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  let i₀ : Fin n := ⟨0, by omega⟩
  let x : Fin n → K := fun i ↦ if i = i₀ then a i + ((ϖ ^ m : Kˣ) : K) else a i
  refine ⟨x, ?_, fun hsub ↦ ?_⟩
  · rw [mem_coordBall_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [x, ite_true, add_sub_cancel_left, UnitaryDoubling.mem_valBall_iff]
      right
      rw [TauCeti.normalizedValuationWithZero_coe,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ]
      rfl
    · simp only [x, hi, ite_false, sub_self]
      exact UnitaryDoubling.zero_mem_valBall m
  · have h0 := (mem_coordBall_iff K).mp hsub i₀
    simp only [x, ite_true, add_sub_cancel_left, UnitaryDoubling.mem_valBall_iff] at h0
    rcases h0 with h0 | hval
    · exact (ϖ ^ m).ne_zero h0
    · rw [TauCeti.normalizedValuationWithZero_coe,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ] at hval
      change WithZero.exp (m + 1) ≤ WithZero.exp m at hval
      rw [WithZero.exp_le_exp] at hval
      omega

/-- **Volume of a coordinate sphere in $K^n$:**
$\mu_{K^n}(S_m(a)) = q^{-n(m+1)}(q^n - 1)$. -/
theorem haarProd_real_coordSphere [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (a : Fin n → K) (m : ℤ) :
    (haarProd K n).real (coordSphere K n a m) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * (m + 1)) * ((Nat.card 𝓀[K] : ℝ) ^ n - 1) := by
  have hsub : coordBall K n a (m + 1) ⊆ coordBall K n a m :=
    coordBall_antitone K n a (by omega)
  have hfin : haarProd K n (coordBall K n a m) ≠ ∞ := by
    rw [haarProd_coordBall]
    exact ENNReal.pow_ne_top (ENNReal.zpow_ne_top
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
  have hfin₁ : haarProd K n (coordBall K n a (m + 1)) ≠ ∞ := by
    rw [haarProd_coordBall]
    exact ENNReal.pow_ne_top (ENNReal.zpow_ne_top
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
  rw [coordSphere_def, Measure.real,
    measure_sdiff hsub (measurableSet_coordBall K n a (m + 1)).nullMeasurableSet hfin₁,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin]
  change (haarProd K n).real (coordBall K n a m) -
      (haarProd K n).real (coordBall K n a (m + 1)) = _
  rw [haarProd_real_coordBall, haarProd_real_coordBall]
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpow : (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * m) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * (m + 1)) * (Nat.card 𝓀[K] : ℝ) ^ n := by
    rw [← zpow_natCast, ← zpow_add₀ hq0]
    congr 1
    ring
  rw [hpow]
  ring

/-- A section `𝓀[K] → 𝒪[K]` of the residue homomorphism mapping `0` to `0`. -/
noncomputable def residueSection (r : 𝓀[K]) : 𝒪[K] := by
  classical
  exact if r = 0 then 0 else Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[K])) r

@[simp]
theorem residueSection_zero : residueSection K 0 = 0 := by
  classical
  simp [residueSection]

@[simp]
theorem residue_residueSection (r : 𝓀[K]) :
    IsLocalRing.residue 𝒪[K] (residueSection K r) = r := by
  classical
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [residueSection, hr, ite_false]
    exact Function.surjInv_eq (IsLocalRing.residue_surjective (R := 𝒪[K])) r

/-- Every element of `𝒪[K]` decomposes uniquely as `residueSection K r + ϖ * y` with `r : 𝓀[K]`
and `y : 𝒪[K]`. -/
theorem existsUnique_integer_decomp {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    ∃! ry : 𝓀[K] × 𝒪[K], x = residueSection K ry.1 + ϖ * ry.2 := by
  have hmem : ϖ ∣ x - residueSection K (IsLocalRing.residue 𝒪[K] x) := by
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      ← IsLocalRing.residue_eq_zero_iff, map_sub, residue_residueSection, sub_self]
  refine ⟨⟨IsLocalRing.residue 𝒪[K] x, Classical.choose hmem⟩, ?_, ?_⟩
  · dsimp only
    have hspec := Classical.choose_spec hmem
    linear_combination hspec
  · rintro ⟨r', y'⟩ hxy
    have hr : IsLocalRing.residue 𝒪[K] x = r' := by
      rw [hxy, map_add, map_mul, residue_residueSection,
        (hϖ.residue_eq_zero_iff_dvd ϖ).mpr dvd_rfl, zero_mul, add_zero]
    subst hr
    have hspec := Classical.choose_spec hmem
    have hy : ϖ * Classical.choose hmem = ϖ * y' := by
      linear_combination -hspec + hxy
    exact Prod.ext rfl (mul_left_cancel₀ hϖ.ne_zero hy.symm)

/-- If `normalizedValuation K ϖ = .ofAdd 1`, then `ϖ` as an element of `𝒪[K]` is irreducible. -/
theorem irreducible_integer_of_normalizedValuation_eq_ofAdd_one {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    Irreducible (⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
      (by simp [hϖ])⟩ : 𝒪[K]) := by
  obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  let u₁ : Kˣ := Units.mk0 (ϖ₁ : K) (fun h ↦ hϖ₁.ne_zero (Subtype.ext h))
  have hv₁ : TauCeti.normalizedValuation K u₁ = .ofAdd 1 :=
    TauCeti.normalizedValuation_irreducible hϖ₁
  have hval_eq : TauCeti.normalizedValuation K ϖ = TauCeti.normalizedValuation K u₁ :=
    hϖ.trans hv₁.symm
  have hu₀ : Units.mk0 (ϖ₀ : K) ϖ.ne_zero = ϖ := Units.ext rfl
  have hdiv : ∀ (a b : 𝒪[K]) (ha : (a : K) ≠ 0) (hb : (b : K) ≠ 0),
      TauCeti.normalizedValuation K (Units.mk0 (a : K) ha) =
        TauCeti.normalizedValuation K (Units.mk0 (b : K) hb) → a ∣ b := by
    intro a b ha hb hveq
    rw [TauCeti.dvd_iff_toAdd_normalizedValuation_le ha hb, hveq]
  have hdvd₁ : ϖ₁ ∣ ϖ₀ := hdiv ϖ₁ ϖ₀ (fun h ↦ hϖ₁.ne_zero (Subtype.ext h)) ϖ.ne_zero
    (by rw [hu₀]; exact hval_eq.symm)
  have hdvd₂ : ϖ₀ ∣ ϖ₁ := hdiv ϖ₀ ϖ₁ ϖ.ne_zero (fun h ↦ hϖ₁.ne_zero (Subtype.ext h))
    (by rw [hu₀]; exact hval_eq)
  exact (associated_of_dvd_dvd hdvd₁ hdvd₂).irreducible hϖ₁

/-- The subball centers of depth `m + 1` inside `coordBall K n a m`, indexed by `Fin n → 𝓀[K]`. -/
noncomputable def subballCenter (n : ℕ) (a : Fin n → K) (m : ℤ) (ϖ : Kˣ)
    (c : Fin n → 𝓀[K]) : Fin n → K :=
  fun i ↦ a i + ((ϖ ^ m : Kˣ) : K) * (residueSection K (c i) : K)

theorem subballCenter_def (n : ℕ) (a : Fin n → K) (m : ℤ) (ϖ : Kˣ) (c : Fin n → 𝓀[K]) :
    subballCenter K n a m ϖ c =
      fun i ↦ a i + ((ϖ ^ m : Kˣ) : K) * (residueSection K (c i) : K) := by
  unfold subballCenter
  rfl

@[simp]
theorem subballCenter_apply (n : ℕ) (a : Fin n → K) (m : ℤ) (ϖ : Kˣ)
    (c : Fin n → 𝓀[K]) (i : Fin n) :
    subballCenter K n a m ϖ c i = a i + ((ϖ ^ m : Kˣ) : K) * (residueSection K (c i) : K) := by
  unfold subballCenter
  rfl

@[simp]
theorem subballCenter_zero (n : ℕ) (a : Fin n → K) (m : ℤ) (ϖ : Kˣ) :
    subballCenter K n a m ϖ 0 = a := by
  ext i
  simp [subballCenter_apply]

/-- `coordBall K n a m` is the pairwise disjoint union over `c : Fin n → 𝓀[K]` of the
subballs `coordBall K n (subballCenter K n a m ϖ c) (m + 1)`. -/
theorem coordBall_eq_iUnion_subballs (n : ℕ) (a : Fin n → K) (m : ℤ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    coordBall K n a m =
      ⋃ c : Fin n → 𝓀[K], coordBall K n (subballCenter K n a m ϖ c) (m + 1) := by
  have hirr := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  have hϖu : TauCeti.IsUniformizer K ϖ := (TauCeti.isUniformizer_def ϖ).mpr hϖ
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  have h1 : (ϖ : K) ^ (m + 1) = (ϖ : K) ^ m * (ϖ : K) := by
    rw [zpow_add₀ ϖ.ne_zero, zpow_one]
  ext x
  simp only [mem_coordBall_iff, mem_iUnion]
  constructor
  · intro hx
    have hi_ex : ∀ i : Fin n, ∃ cᵢ : 𝓀[K],
        x i - (a i + ((ϖ ^ m : Kˣ) : K) * (residueSection K cᵢ : K)) ∈
          UnitaryDoubling.valBall K (m + 1) := by
      intro i
      have hmem := hx i
      rw [UnitaryDoubling.valBall_eq_smul_integer hϖu m, mem_smul_set] at hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      rw [smul_eq_mul] at hy_eq
      obtain ⟨⟨cᵢ, zᵢ⟩, hyz, -⟩ := existsUnique_integer_decomp K hirr ⟨y, hy⟩
      refine ⟨cᵢ, ?_⟩
      rw [UnitaryDoubling.valBall_eq_smul_integer hϖu (m + 1), mem_smul_set]
      refine ⟨(zᵢ : K), zᵢ.2, ?_⟩
      have hy_val : y = (residueSection K cᵢ : K) + (ϖ : K) * (zᵢ : K) :=
        congrArg Subtype.val hyz
      rw [smul_eq_mul, h1, Units.val_zpow_eq_zpow_val]
      linear_combination hy_eq - (ϖ : K) ^ m * hy_val
    choose c hc using hi_ex
    exact ⟨c, fun i ↦ by simpa [subballCenter_apply] using hc i⟩
  · rintro ⟨c, hc⟩ i
    have hmem := hc i
    rw [subballCenter_apply, UnitaryDoubling.valBall_eq_smul_integer hϖu (m + 1),
      mem_smul_set] at hmem
    obtain ⟨z, hz, hz_eq⟩ := hmem
    rw [smul_eq_mul, Units.val_zpow_eq_zpow_val] at hz_eq
    rw [UnitaryDoubling.valBall_eq_smul_integer hϖu m, mem_smul_set]
    let z₀ : 𝒪[K] := ⟨z, hz⟩
    refine ⟨((residueSection K (c i) + ϖ₀ * z₀ : 𝒪[K]) : K),
      (residueSection K (c i) + ϖ₀ * z₀).2, ?_⟩
    rw [smul_eq_mul, Subring.coe_add, Subring.coe_mul, mul_add, ← mul_assoc,
      show (ϖ : K) ^ m * (ϖ₀ : K) = (ϖ : K) ^ (m + 1) from h1.symm, hz_eq]
    ring

/-- Distinct cosets `c ≠ c'` give disjoint subballs of depth `m + 1`. -/
theorem pairwiseDisjoint_subballs (n : ℕ) (a : Fin n → K) (m : ℤ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    Pairwise (Function.onFun Disjoint
      fun c : Fin n → 𝓀[K] ↦ coordBall K n (subballCenter K n a m ϖ c) (m + 1)) := by
  have hirr := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  have hϖu : TauCeti.IsUniformizer K ϖ := (TauCeti.isUniformizer_def ϖ).mpr hϖ
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  have h1 : (ϖ : K) ^ (m + 1) = (ϖ : K) ^ m * (ϖ : K) := by
    rw [zpow_add₀ ϖ.ne_zero, zpow_one]
  intro c₁ c₂ hne
  change Disjoint (coordBall K n (subballCenter K n a m ϖ c₁) (m + 1))
    (coordBall K n (subballCenter K n a m ϖ c₂) (m + 1))
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have hmem₁ := (mem_coordBall_iff K).mp hx₁ i
  have hmem₂ := (mem_coordBall_iff K).mp hx₂ i
  rw [subballCenter_apply, UnitaryDoubling.valBall_eq_smul_integer hϖu (m + 1),
    mem_smul_set] at hmem₁
  rw [subballCenter_apply, UnitaryDoubling.valBall_eq_smul_integer hϖu (m + 1),
    mem_smul_set] at hmem₂
  obtain ⟨z₁, hz₁_mem, hz₁⟩ := hmem₁
  obtain ⟨z₂, hz₂_mem, hz₂⟩ := hmem₂
  rw [smul_eq_mul, Units.val_zpow_eq_zpow_val] at hz₁ hz₂
  have heq : (residueSection K (c₁ i) : K) + (ϖ : K) * z₁ =
      (residueSection K (c₂ i) : K) + (ϖ : K) * z₂ := by
    apply mul_left_cancel₀ (zpow_ne_zero m ϖ.ne_zero)
    have hdiff : (ϖ : K) ^ m * ((residueSection K (c₁ i) : K) + (ϖ : K) * z₁) -
        (ϖ : K) ^ m * ((residueSection K (c₂ i) : K) + (ϖ : K) * z₂) = 0 := by
      rw [mul_add, ← mul_assoc, ← h1, hz₁, mul_add, ← mul_assoc, ← h1, hz₂]
      ring
    exact sub_eq_zero.mp hdiff
  have heq₀ : residueSection K (c₁ i) + ϖ₀ * ⟨z₁, hz₁_mem⟩ =
      residueSection K (c₂ i) + ϖ₀ * ⟨z₂, hz₂_mem⟩ :=
    Subtype.ext heq
  have hres := congrArg (IsLocalRing.residue 𝒪[K]) heq₀
  simpa [map_add, map_mul, (hirr.residue_eq_zero_iff_dvd ϖ₀).mpr dvd_rfl] using hres

/-- A coordinate sphere `coordSphere K n a m` is the disjoint union of `(Nat.card 𝓀[K]) ^ n - 1`
subballs of depth `m + 1`. -/
theorem coordSphere_eq_iUnion_subballs (n : ℕ) (a : Fin n → K) (m : ℤ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    coordSphere K n a m =
      ⋃ c : {c : Fin n → 𝓀[K] // c ≠ 0},
        coordBall K n (subballCenter K n a m ϖ c.1) (m + 1) := by
  rw [coordSphere_def, coordBall_eq_iUnion_subballs K n a m hϖ]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨⟨c, hxc⟩, hx0⟩
    refine ⟨c, ?_, hxc⟩
    rintro rfl
    rw [subballCenter_zero] at hxc
    exact hx0 hxc
  · rintro ⟨c, hc0, hxc⟩
    refine ⟨⟨c, hxc⟩, fun hx0 ↦ hc0 ?_⟩
    by_contra hne
    have hdisj := pairwiseDisjoint_subballs K n a m hϖ hne
    change Disjoint _ _ at hdisj
    rw [Set.disjoint_left] at hdisj
    apply hdisj hxc
    dsimp only
    rwa [subballCenter_zero]

end CoordinateSpheresAndSubballs

/-! ### 3. $q$-Adic Rationals, Reduction Modulo $q - 1$, and the Serre Invariant -/

section QAdicModAndSerreInvariant

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In `ZMod (Nat.card 𝓀[K] - 1)`, the residue field cardinality `q = Nat.card 𝓀[K]` satisfies
`q ≡ 1 (mod q - 1)`. -/
theorem natCard_residueField_cast_zmod :
    ((Nat.card 𝓀[K] : ℕ) : ZMod (Nat.card 𝓀[K] - 1)) = 1 := by
  have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hsub : Nat.card 𝓀[K] = (Nat.card 𝓀[K] - 1) + 1 := (Nat.sub_add_cancel hq.le).symm
  rw [hsub, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

/-- A real number `r : ℝ` is a $q$-adic rational ($r \in \mathbb{Z}[1/q]$) if `r = a / q ^ b`
for some `a : ℤ` and `b : ℕ`. -/
def IsQAdicRat (r : ℝ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), r = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b

theorem isQAdicRat_def (r : ℝ) :
    IsQAdicRat K r = ∃ (a : ℤ) (b : ℕ), r = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
  unfold IsQAdicRat
  rfl

/-- Any integer power `q ^ z` (`z : ℤ`) is a $q$-adic rational. -/
theorem isQAdicRat_zpow (z : ℤ) :
    IsQAdicRat K ((Nat.card 𝓀[K] : ℝ) ^ z) := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    exact ⟨(Nat.card 𝓀[K] : ℤ) ^ z, 0, by simp⟩
  · lift (-z) to ℕ using (by omega) with b hb
    have hzb : z = -(b : ℤ) := by omega
    refine ⟨1, b, ?_⟩
    rw [hzb, zpow_neg, zpow_natCast, Int.cast_one, one_div]

/-- `0` is a $q$-adic rational. -/
theorem isQAdicRat_zero : IsQAdicRat K 0 :=
  ⟨0, 0, by simp⟩

/-- Sum of two $q$-adic rationals is a $q$-adic rational. -/
theorem isQAdicRat_add {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    IsQAdicRat K (r₁ + r₂) := by
  obtain ⟨a₁, b₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, rfl⟩ := h₂
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨a₁ * (Nat.card 𝓀[K] : ℤ) ^ b₂ + a₂ * (Nat.card 𝓀[K] : ℤ) ^ b₁, b₁ + b₂, ?_⟩
  push_cast
  rw [pow_add, add_div, mul_div_mul_right _ _ (pow_ne_zero _ hq),
    mul_comm (a₂ : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hq)]

/-- Negation of a $q$-adic rational is a $q$-adic rational. -/
theorem isQAdicRat_neg {r : ℝ} (h : IsQAdicRat K r) : IsQAdicRat K (-r) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨-a, b, by push_cast; ring⟩

/-- Difference of two $q$-adic rationals is a $q$-adic rational. -/
theorem isQAdicRat_sub {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    IsQAdicRat K (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact isQAdicRat_add K h₁ (isQAdicRat_neg K h₂)

/-- Product of two $q$-adic rationals is a $q$-adic rational. -/
theorem isQAdicRat_mul {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    IsQAdicRat K (r₁ * r₂) := by
  obtain ⟨a₁, b₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, rfl⟩ := h₂
  refine ⟨a₁ * a₂, b₁ + b₂, ?_⟩
  push_cast
  rw [pow_add, div_mul_div_comm]

/-- If `(a₁ : ℝ) / q ^ b₁ = (a₂ : ℝ) / q ^ b₂`, then `a₁ ≡ a₂ (mod q - 1)` in
`ZMod (Nat.card 𝓀[K] - 1)`. -/
theorem qAdicRat_modEq_of_eq {a₁ a₂ : ℤ} {b₁ b₂ : ℕ}
    (heq : (a₁ : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b₁ = (a₂ : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b₂) :
    (a₁ : ZMod (Nat.card 𝓀[K] - 1)) = (a₂ : ZMod (Nat.card 𝓀[K] - 1)) := by
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (a₁ : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ b₂ = (a₂ : ℝ) * (Nat.card 𝓀[K] : ℝ) ^ b₁ := by
    rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)] at heq
    exact heq
  have hint : a₁ * (Nat.card 𝓀[K] : ℤ) ^ b₂ = a₂ * (Nat.card 𝓀[K] : ℤ) ^ b₁ := by
    exact_mod_cast hmul
  have hmod := congrArg (Int.cast : ℤ → ZMod (Nat.card 𝓀[K] - 1)) hint
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, natCard_residueField_cast_zmod,
    one_pow, mul_one] using hmod

/-- The canonical ring homomorphism from $q$-adic rationals `r : ℝ` (with `hr : IsQAdicRat K r`)
to `ZMod (Nat.card 𝓀[K] - 1)`, sending `a / q ^ b` to `a mod (q - 1)`. -/
noncomputable def qRatMod {r : ℝ} (hr : IsQAdicRat K r) : ZMod (Nat.card 𝓀[K] - 1) :=
  let hex : ∃ (a : ℤ) (b : ℕ), r = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := hr
  ((Classical.choose hex : ℤ) : ZMod (Nat.card 𝓀[K] - 1))

theorem qRatMod_eq_of_eq {r : ℝ} (hr : IsQAdicRat K r) (a : ℤ) (b : ℕ)
    (heq : r = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    qRatMod K hr = (a : ZMod (Nat.card 𝓀[K] - 1)) := by
  let hex : ∃ (a : ℤ) (b : ℕ), r = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := hr
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact qAdicRat_modEq_of_eq K (hspec.symm.trans heq)

@[simp]
theorem qRatMod_zero : qRatMod K (isQAdicRat_zero K) = 0 := by
  rw [qRatMod_eq_of_eq K (isQAdicRat_zero K) 0 0 (by simp), Int.cast_zero]

@[simp]
theorem qRatMod_zpow (z : ℤ) : qRatMod K (isQAdicRat_zpow K z) = 1 := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz
    rw [qRatMod_eq_of_eq K (isQAdicRat_zpow K z) ((Nat.card 𝓀[K] : ℤ) ^ z) 0 (by simp)]
    simp [natCard_residueField_cast_zmod]
  · lift (-z) to ℕ using (by omega) with b hb
    have hzb : z = -(b : ℤ) := by omega
    rw [qRatMod_eq_of_eq K (isQAdicRat_zpow K z) 1 b
      (by rw [hzb, zpow_neg, zpow_natCast, Int.cast_one, one_div]), Int.cast_one]

@[simp]
theorem qRatMod_add {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    qRatMod K (isQAdicRat_add K h₁ h₂) = qRatMod K h₁ + qRatMod K h₂ := by
  have ⟨a₁, b₁, hr₁⟩ := h₁
  have ⟨a₂, b₂, hr₂⟩ := h₂
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsum : r₁ + r₂ =
      ((a₁ * (Nat.card 𝓀[K] : ℤ) ^ b₂ + a₂ * (Nat.card 𝓀[K] : ℤ) ^ b₁ : ℤ) : ℝ) /
        (Nat.card 𝓀[K] : ℝ) ^ (b₁ + b₂) := by
    rw [hr₁, hr₂]
    push_cast
    rw [pow_add, add_div, mul_div_mul_right _ _ (pow_ne_zero _ hq),
      mul_comm (a₂ : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hq)]
  rw [qRatMod_eq_of_eq K (isQAdicRat_add K h₁ h₂) _ _ hsum,
    qRatMod_eq_of_eq K h₁ a₁ b₁ hr₁, qRatMod_eq_of_eq K h₂ a₂ b₂ hr₂]
  simp [natCard_residueField_cast_zmod]

@[simp]
theorem qRatMod_sub {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    qRatMod K (isQAdicRat_sub K h₁ h₂) = qRatMod K h₁ - qRatMod K h₂ := by
  have ⟨a₁, b₁, hr₁⟩ := h₁
  have ⟨a₂, b₂, hr₂⟩ := h₂
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdiff : r₁ - r₂ =
      ((a₁ * (Nat.card 𝓀[K] : ℤ) ^ b₂ - a₂ * (Nat.card 𝓀[K] : ℤ) ^ b₁ : ℤ) : ℝ) /
        (Nat.card 𝓀[K] : ℝ) ^ (b₁ + b₂) := by
    rw [hr₁, hr₂]
    push_cast
    rw [pow_add, sub_div, mul_div_mul_right _ _ (pow_ne_zero _ hq),
      mul_comm (a₂ : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hq)]
  rw [qRatMod_eq_of_eq K (isQAdicRat_sub K h₁ h₂) _ _ hdiff,
    qRatMod_eq_of_eq K h₁ a₁ b₁ hr₁, qRatMod_eq_of_eq K h₂ a₂ b₂ hr₂]
  simp [natCard_residueField_cast_zmod]

@[simp]
theorem qRatMod_mul {r₁ r₂ : ℝ} (h₁ : IsQAdicRat K r₁) (h₂ : IsQAdicRat K r₂) :
    qRatMod K (isQAdicRat_mul K h₁ h₂) = qRatMod K h₁ * qRatMod K h₂ := by
  have ⟨a₁, b₁, hr₁⟩ := h₁
  have ⟨a₂, b₂, hr₂⟩ := h₂
  have hprod : r₁ * r₂ = ((a₁ * a₂ : ℤ) : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ (b₁ + b₂) := by
    rw [hr₁, hr₂]
    push_cast
    rw [pow_add, div_mul_div_comm]
  rw [qRatMod_eq_of_eq K (isQAdicRat_mul K h₁ h₂) _ _ hprod,
    qRatMod_eq_of_eq K h₁ a₁ b₁ hr₁, qRatMod_eq_of_eq K h₂ a₂ b₂ hr₂]
  simp

section SerreInvariant

variable [MeasurableSpace K] [BorelSpace K]

/-- **The Serre invariant `i(X) ∈ ZMod (q - 1)`** (`Section 2`, line 258 & `Theorem \ref{Serre1}`):
given an `AnalyticVolumeMeasure` whose total volume `μω.measure.real Set.univ` is a $q$-adic
rational `huniv : IsQAdicRat K (μω.measure.real Set.univ)`, `serreInvariant K μω huniv` is its
canonical residue `qRatMod K huniv : ZMod (Nat.card 𝓀[K] - 1)`. -/
noncomputable def serreInvariant {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ)) : ZMod (Nat.card 𝓀[K] - 1) :=
  qRatMod K huniv

theorem serreInvariant_def {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ)) :
    serreInvariant K μω huniv = qRatMod K huniv := by
  unfold serreInvariant
  rfl

/-- If `μω.measure.real Set.univ = a / q ^ b` (`a, b : ℕ`), then
`serreInvariant K μω huniv = (a : ZMod (q - 1))`. -/
theorem serreInvariant_eq_of_univ_eq {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    {ω : NowhereVanishingAnalyticForm K n X} (μω : AnalyticVolumeMeasure K ω)
    (huniv : IsQAdicRat K (μω.measure.real Set.univ)) (a b : ℕ)
    (hab : μω.measure.real Set.univ = (a : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b) :
    serreInvariant K μω huniv = (a : ZMod (Nat.card 𝓀[K] - 1)) := by
  rw [serreInvariant_def, qRatMod_eq_of_eq K huniv (a : ℤ) b (by simpa using hab),
    Int.cast_natCast]

/-- For any `a : Fin n → K` and `m : ℤ`, `(haarProd K n).real (coordSphere K n a m)` is a
$q$-adic rational. -/
theorem isQAdicRat_haarProd_real_coordSphere (n : ℕ) (a : Fin n → K) (m : ℤ) :
    IsQAdicRat K ((haarProd K n).real (coordSphere K n a m)) := by
  rw [haarProd_real_coordSphere]
  rcases le_or_gt 0 ((n : ℤ) * (m + 1)) with h | h
  · lift (n : ℤ) * (m + 1) to ℕ using h with b hb
    refine ⟨(Nat.card 𝓀[K] : ℤ) ^ n - 1, b, ?_⟩
    have hexp : -(n : ℤ) * (m + 1) = -(b : ℤ) := by linarith
    rw [hexp, zpow_neg, zpow_natCast, div_eq_inv_mul]
    push_cast
    rfl
  · lift (-(n : ℤ) * (m + 1)) to ℕ using (by linarith) with k hk
    refine ⟨(Nat.card 𝓀[K] : ℤ) ^ k * ((Nat.card 𝓀[K] : ℤ) ^ n - 1), 0, ?_⟩
    simp

/-- **Lemma 4.1:** The Serre invariant of a coordinate sphere $S_m(a)$
in $K^n$ vanishes modulo $q - 1$. -/
theorem serreInvariant_coordSphere_eq_zero (n : ℕ) (a : Fin n → K) (m : ℤ) :
    qRatMod K (isQAdicRat_haarProd_real_coordSphere K n a m) = 0 := by
  rcases le_or_gt 0 ((n : ℤ) * (m + 1)) with h | h
  · lift (n : ℤ) * (m + 1) to ℕ using h with b hb
    have heq : (haarProd K n).real (coordSphere K n a m) =
        (((Nat.card 𝓀[K] : ℤ) ^ n - 1 : ℤ) : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ b := by
      rw [haarProd_real_coordSphere]
      have hexp : -(n : ℤ) * (m + 1) = -(b : ℤ) := by linarith
      rw [hexp, zpow_neg, zpow_natCast, div_eq_inv_mul]
      push_cast
      rfl
    rw [qRatMod_eq_of_eq K _ _ b heq]
    simp [natCard_residueField_cast_zmod]
  · lift (-(n : ℤ) * (m + 1)) to ℕ using (by linarith) with k hk
    have heq : (haarProd K n).real (coordSphere K n a m) =
        (((Nat.card 𝓀[K] : ℤ) ^ k * ((Nat.card 𝓀[K] : ℤ) ^ n - 1) : ℤ) : ℝ) /
          (Nat.card 𝓀[K] : ℝ) ^ 0 := by
      rw [haarProd_real_coordSphere]
      rw [← hk]
      simp
    rw [qRatMod_eq_of_eq K _ _ 0 heq]
    simp [natCard_residueField_cast_zmod]

/-- The total volume of `DisjointPolydisc K r n` under `disjointPolydiscVolumeMeasure K r n` is
a $q$-adic rational (in fact, the integer `r`). -/
theorem isQAdicRat_disjointPolydisc_univ (r n : ℕ) :
    @IsQAdicRat K _ _ _ _
      ((@LocalField.AnalyticVolumeMeasure.measure K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
        (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
        (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)).real Set.univ) :=
  ⟨(r : ℤ), 0, by simp⟩

/-- **Theorem 2.1:** The disjoint union $r \cdot \mathcal{O}_K^n$
has unit-form volume `r`, so its Serre invariant is `(r : ZMod (q - 1))`. -/
theorem serreInvariant_disjointPolydisc (r n : ℕ) :
    @serreInvariant K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
        (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
        (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)
        (isQAdicRat_disjointPolydisc_univ K r n) =
      (r : ZMod (Nat.card 𝓀[K] - 1)) := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  have hmeas : (disjointPolydiscVolumeMeasure K r n).measure.real Set.univ =
      (r : ℝ) / (Nat.card 𝓀[K] : ℝ) ^ 0 := by
    simp
  exact serreInvariant_eq_of_univ_eq K (disjointPolydiscVolumeMeasure K r n)
    (isQAdicRat_disjointPolydisc_univ K r n) r 0 hmeas

/-- Two disjoint polydisc manifolds $r \cdot \mathcal{O}_K^n$ and $r' \cdot \mathcal{O}_K^n$
have the same Serre invariant if and only if $r \equiv r' \pmod{q - 1}$. -/
theorem serreInvariant_disjointPolydisc_eq_iff (r r' n : ℕ) :
    @serreInvariant K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
        (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
        (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)
        (isQAdicRat_disjointPolydisc_univ K r n) =
      @serreInvariant K _ _ _ _ _ _ n (DisjointPolydisc K r' n) _ _
        (disjointPolydiscChartedSpace K r' n) (disjointPolydisc_hasGroupoid K r' n)
        (disjointPolydiscTopForm K r' n) (disjointPolydiscVolumeMeasure K r' n)
        (isQAdicRat_disjointPolydisc_univ K r' n) ↔
      r ≡ r' [MOD Nat.card 𝓀[K] - 1] := by
  rw [serreInvariant_disjointPolydisc, serreInvariant_disjointPolydisc,
    ZMod.natCast_eq_natCast_iff]

end SerreInvariant

end QAdicModAndSerreInvariant

end Papers.arxiv_2511_20631
