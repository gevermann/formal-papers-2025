module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2509_03697.Defs
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals
/-!
# Restricted Green's Function, Trapped Random Walk Equivalence, Decorrelation, and Finite Traps
Formalizes Sections 2.2, 3, and 4.1 of `arXiv:2509.03697v1`: $\Delta_n = \Lambda_n(I_n - P_n)$,
Markov representation of $(P_n^k)_{x,y}$, $\sum_{y \in V_n} Q_n(x, y) = \mathbb{E}_x(T_n) < \infty$,
$G_n = \Delta_n^{-1}$, $\mathbb{E}_x(T) = \sup_n \mathbb{E}_x(T_n)$, Proposition 3.6, system (8),
Theorem 2.1, Proposition 4.3, and Propositions 2.20 & 4.1.
-/
@[expose] public section
namespace Papers.arxiv_2509_03697
open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
  TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Matrix
attribute [local instance] Classical.propDecidable
local notation "Vn" => truncatedVolume
local notation "En" => truncatedExitSet
local notation "Pn" => truncatedTransitionMatrix
local notation "Qn" => occupationSeries
local notation "Qm" => occupationMatrix
local notation "Ge" => truncatedGreenENNReal
local notation "ETn" => expectedTruncatedStoppingTime
local notation "ET" => expectedStoppingTime
local notation "tK" => trappedWalkKernel
local notation "vD" => vertexDeg
local notation "ofR" => ENNReal.ofReal
local notation "mDisc" => MeasurableSet.of_discrete
local notation "mSing" => measurableSet_singleton
local notation "mc_pref" => markovChainLaw_map_prefix_apply_singleton
local notation "iteL" => ite_eq_left
local notation "iteR" => ite_eq_right
local notation "mDirac" => Measure.dirac
local notation "mcLaw" => markovChainLaw
local notation "hitA" => hittingAfter
local notation "Nb" => IsIntNeighbor
local notation "sSt" => siteState
local notation "kSt" => sinkState
local notation "WSt" => WalkState
local notation "p23" => ((2 : ℝ≥0∞) / 3)
local notation "i2" => (2⁻¹ : ℝ≥0∞)
local notation "i3" => (3⁻¹ : ℝ≥0∞)
private abbrev snocSink {n : ℕ} (z : Fin (n + 1) → ℤ) : Fin (n + 2) → WalkState := Fin.snoc (α :=
  fun _ ↦ WalkState) (fun i ↦ siteState (z i)) sinkState
/-! ### 1. Laplacian factorization and nonnegativity of $P_n^k$ -/
private lemma tdm_def (D : Set ℤ) (n : ℕ) : truncatedDegreeMatrix D n = Matrix.diagonal fun x ↦
  (vD D x.1 : ℝ) := rfl
theorem vertexDeg_cast_pos (D : Set ℤ) (x : ℤ) : (0 : ℝ) < (vertexDeg D x : ℝ) := Nat.cast_pos.mpr
  (vertexDeg_pos D x)
theorem vertexDeg_cast_ne_zero (D : Set ℤ) (x : ℤ) : (vertexDeg D x : ℝ) ≠ 0 :=
  (vertexDeg_cast_pos D x).ne'
theorem vertexDeg_ennreal_ne_zero (D : Set ℤ) (x : ℤ) : (vertexDeg D x : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (vertexDeg_pos D x).ne'
theorem vertexDeg_ennreal_ne_top (D : Set ℤ) (x : ℤ) : (vertexDeg D x : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.natCast_ne_top (vertexDeg D x)
/-- Factorization $\Delta_n = \Lambda_n (I_n - P_n)$ on $V_n = \llbracket -n, n \rrbracket$. -/
theorem truncatedLaplacian_eq_mul_one_sub (D : Set ℤ) (n : ℕ) : truncatedLaplacian D n =
  truncatedDegreeMatrix D n * (1 - Pn D n) := (by
  ext x y; rw [tdm_def, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
    truncatedLaplacian_apply, truncatedTransitionMatrix_apply, graphLaplacian_def]; by_cases hxy : x
    = y; exacts [ (by
    subst hxy; have hnot : ¬ Nb x.1 x.1 := fun h ↦ h.ne rfl; rw [iteL rfl, iteL rfl, iteR hnot,
      sub_zero, mul_one]), (by
    have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h); rw [iteR hxy', iteR hxy, zero_sub,
      mul_neg]; by_cases hnb : Nb x.1 y.1; exacts [ (by
      rw [iteL hnb, iteL hnb, mul_inv_cancel₀ (vertexDeg_cast_ne_zero D x.1)]), (by
      rw [iteR hnb, iteR hnb, mul_zero, neg_zero])])])
theorem truncatedTransitionMatrix_nonneg (D : Set ℤ) (n : ℕ) (x y : Vn n) : 0 ≤ Pn D n x y := (by
  rw [truncatedTransitionMatrix_apply]; split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _),
    le_rfl])
theorem truncatedTransitionMatrix_pow_nonneg (D : Set ℤ) (n k : ℕ) (x y : Vn n) : 0 ≤ ((Pn D n) ^ k)
  x y := Nat.rec (fun _ ↦ by rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity) (fun _ ih x
  ↦ by
    rw [pow_succ', Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
      (truncatedTransitionMatrix_nonneg D n x z) (ih z))
    k x
/-! ### 2. Connection between $P_n^k$ and the Markov chain on $V_n$ -/
private noncomputable abbrev tLaw (D : Set ℤ) (x : ℤ) : Measure (ℕ → WSt) := mcLaw (mDirac (sSt x))
  (tK D)
/-- Event that the trapped random walk stays inside $V_n$ up to time $k$ and is at $y$ at $k$. -/
def truncatedSurvivalAtEvent (n k : ℕ) (y : Vn n) : Set (ℕ → WSt) := {ω | (k : WithTop ℕ) < hitA
  (fun m ω ↦ ω m) (En n) 0 ω ∧ ω k = sSt y.1}
private lemma mENN : Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) := measurable_of_countable _
private lemma mHit (A : Set WSt) (m : ℕ) : Measurable (hitA (fun k (ω : ℕ → WSt) ↦ ω k) A m) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := m) (mDisc : MeasurableSet
  A)).measurable'
private lemma mSurv (n k : ℕ) (y : Vn n) : MeasurableSet (truncatedSurvivalAtEvent n k y) :=
  ((measurableSet_Ioi : MeasurableSet (Ioi (k : WithTop ℕ))).preimage (mHit (En n) 0)).inter ((mSing
  (sSt y.1)).preimage (measurable_pi_apply k))
theorem lintegral_trappedWalkKernel_eq_sum_truncatedVolume {D : Set ℤ} {n : ℕ} (x : Vn n)
  {f : WSt → ℝ≥0∞} (hf : ∀ u ∈ En n, f u = 0) : ∫⁻ u, f u ∂(tK D (sSt x.1)) = ∑ z : Vn n, ofR (Pn D
  n x z) * f (sSt z.1) := (by
  have hsink : f kSt = 0 := hf kSt (sinkState_mem_truncatedExitSet n); have hdeg : ofR ((vD D x.1 :
    ℝ)⁻¹) = (vD D x.1 : ℝ≥0∞)⁻¹ := (by
    rw [ENNReal.ofReal_inv_of_pos (vertexDeg_cast_pos D x.1), ENNReal.ofReal_natCast]); have hL : ∫⁻
    u, f u ∂(tK D (sSt x.1)) = (vD D x.1 : ℝ≥0∞)⁻¹ * f (sSt (x.1 - 1)) + (vD D x.1 : ℝ≥0∞)⁻¹ * f
    (sSt (x.1 + 1)) := (by
    by_cases hx : x.1 ∈ D; exacts [ (by
      rw [lintegral_trappedWalkKernel_site_of_mem hx, hsink, mul_zero, add_zero, vertexDeg_of_mem
        hx, Nat.cast_ofNat]), (by
      rw [lintegral_trappedWalkKernel_site_of_notMem hx, vertexDeg_of_notMem hx, Nat.cast_ofNat])]);
    have hterm (w : ℤ) : (vD D x.1 : ℝ≥0∞)⁻¹ * f (sSt w) = ∑ z : Vn n, (if z.1 = w then (vD D x.1 :
    ℝ≥0∞)⁻¹ * f (sSt z.1) else 0) := (by
    by_cases hw : w ∈ Vn n; exacts [ (by
      rw [Finset.sum_eq_single (⟨w, hw⟩ : Vn n)]; exacts [by simp, fun z _ hne ↦ iteR (fun h ↦ hne
        (Subtype.ext h)), fun hnot ↦ absurd (Finset.mem_univ _) hnot]), (by
      rw [hf (sSt w) (siteState_mem_truncatedExitSet_iff.mpr hw), mul_zero]; exact
        (Finset.sum_eq_zero fun z _ ↦ iteR (fun h : z.1 = w ↦ hw (h ▸ z.2))).symm)]); rw [hL, hterm
    (x.1 - 1), hterm (x.1 + 1), ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_;
    rw [truncatedTransitionMatrix_apply]; by_cases h1 : z.1 = x.1 - 1; exacts [ (by
    have h2 : z.1 ≠ x.1 + 1 := (by omega); have hnb : Nb x.1 z.1 := Or.inr h1; rw [iteL h1, iteR h2,
      add_zero, iteL hnb, hdeg]), (by
    by_cases h2 : z.1 = x.1 + 1; exacts [ (by
      have hnb : Nb x.1 z.1 := Or.inl h2; rw [iteR h1, iteL h2, zero_add, iteL hnb, hdeg]), (by
      have hnb : ¬ Nb x.1 z.1 := (by rw [isIntNeighbor_iff]; tauto); rw [iteR h1, iteR h2, zero_add,
        iteR hnb, ENNReal.ofReal_zero, zero_mul])])])
private lemma hit0 {S : Type*} {A : Set S} {ω : ℕ → S} (hω : ω 0 ∈ A) : hitA (fun m ω ↦ ω m) A 0 ω =
  0 := le_bot_iff.mp (hittingAfter_le_of_mem le_rfl hω)
private lemma hit1 {S : Type*} {A : Set S} {ω : ℕ → S} (hω : ω 0 ∉ A) : hitA (fun m ω ↦ ω m) A 0 ω =
  1 + hitA (fun m ω ↦ ω m) A 0 (shift S ω) := (by
  rw [← hittingAfter_one_eq_one_add_shift]; apply WithTop.eq_of_forall_le_coe_iff; intro m; rw
    [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]; refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦
    ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩; rcases eq_or_ne j 0 with rfl |
    hj0; exacts [absurd hjA hω, ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩])
/-- $(P_n^k)_{x,y}$ equals the probability under the trapped random walk started at $x \in V_n$ of
staying inside $V_n$ up to time $k$ and visiting $y \in V_n$ at time $k$. -/
theorem truncatedTransitionMatrix_pow_eq_measure (D : Set ℤ) (n k : ℕ) (x y : Vn n) : ofR (((Pn D n)
  ^ k) x y) = mcLaw (mDirac (sSt x.1)) (tK D) (truncatedSurvivalAtEvent n k y) := by
  refine Nat.rec (fun x ↦ ?_) (fun k ih x ↦ ?_) k x
  · rw [pow_zero, Matrix.one_apply]; have hx_not : sSt x.1 ∉ En n :=
      siteState_mem_truncatedExitSet_iff.not.mpr (not_not.mpr x.2); have hae : ∀ᵐ ω ∂(tLaw D x.1), ω
      0 = sSt x.1 := (tK D).ae_eval_zero_eq_self (sSt x.1); by_cases hxy : x = y; exacts [ (by
      subst hxy; rw [iteL rfl, ENNReal.ofReal_one, ← (measure_univ : tLaw D x.1 univ = 1)]; refine
        measure_congr (eventuallyEqSet_univ.mpr ?_).symm; filter_upwards [hae] with ω hω; rw
        [truncatedSurvivalAtEvent, mem_ofPred_eq, hit1 (hω ▸ hx_not)]; exact ⟨(zero_lt_one : (0 :
        WithTop ℕ) < 1).trans_le le_self_add, hω⟩), (by
      rw [iteR hxy, ENNReal.ofReal_zero]; symm; rw [measure_eq_zero_iff_ae_notMem]; filter_upwards
        [hae] with ω hω hmem; have hxy' : x.1 = y.1 := (by
        have := hω.symm.trans hmem.2; injection this); exact hxy (Subtype.ext hxy'))]
  · have hx_not : sSt x.1 ∉ En n := siteState_mem_truncatedExitSet_iff.not.mpr (not_not.mpr x.2);
      have hae : ∀ᵐ ω ∂(tLaw D x.1), ω 0 = sSt x.1 := (tK D).ae_eval_zero_eq_self (sSt x.1)
    have hshift_ae : (truncatedSurvivalAtEvent n (k + 1) y : Set (ℕ → WSt)) =ᵐ[tLaw D x.1] (shift
      WSt)^[1] ⁻¹' (truncatedSurvivalAtEvent n k y) := by
      filter_upwards [hae] with ω hω
      simp only [iterate_one, mem_preimage,
        truncatedSurvivalAtEvent, mem_ofPred_eq, hit1 (hω ▸ hx_not), shift_apply, add_comm k 1]
      have hlt : ((1 + k : ℕ) : WithTop ℕ) < 1 + hitA (fun m ω ↦ ω m) (En n) 0 (shift WSt ω) ↔
          (k : WithTop ℕ) < hitA (fun m ω ↦ ω m) (En n) 0 (shift WSt ω) := by
        induction hitA (fun m ω ↦ ω m) (En n) 0 (shift WSt ω) using WithTop.recTopCoe with
        | top => simp
        | coe m =>
          exact WithTop.coe_lt_coe.trans ((show 1 + k < 1 + m ↔ k < m by omega).trans
            WithTop.coe_lt_coe.symm)
      simp only [hlt]
    have hE_meas := mSurv n k y; have hstep : tLaw D x.1 (truncatedSurvivalAtEvent n (k + 1) y) = ∫⁻
      u, mcLaw (mDirac u) (tK D) (truncatedSurvivalAtEvent n k y) ∂(tK D (sSt x.1)) := (by
      rw [measure_congr hshift_ae, ← Measure.map_apply (measurable_shift_iterate 1) hE_meas,
        Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind (tK D).measurable,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply hE_meas (tK
        D).markovChainKernel.aemeasurable]; exact lintegral_congr fun u ↦ (by
        rw [Kernel.markovChainKernel_apply])); have hzero : ∀ u ∈ En n, mcLaw (mDirac u) (tK D)
      (truncatedSurvivalAtEvent n k y) = 0 := fun u hu ↦ (by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [(tK D).ae_eval_zero_eq_self u] with ω hω
        hmem; exact not_lt_bot (hit0 (hω ▸ hu) ▸ hmem.1)); rw [hstep,
      lintegral_trappedWalkKernel_eq_sum_truncatedVolume x hzero]; simp_rw [← ih]; rw [pow_succ',
      Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg
      (truncatedTransitionMatrix_nonneg D n x z) (truncatedTransitionMatrix_pow_nonneg D n k z y)];
      exact Finset.sum_congr rfl fun z _ ↦ ENNReal.ofReal_mul (truncatedTransitionMatrix_nonneg D n
      x z)
theorem sum_truncatedTransitionMatrix_pow_eq_measure_gt (D : Set ℤ) (n k : ℕ) (x : Vn n) : ∑ y : Vn
  n, ofR (((Pn D n) ^ k) x y) = mcLaw (mDirac (sSt x.1)) (tK D) {ω | (k : WithTop ℕ) < hitA (fun m ω
  ↦ ω m) (En n) 0 ω} := by
  simp_rw [truncatedTransitionMatrix_pow_eq_measure]; have hdisj : PairwiseDisjoint (↑(Finset.univ :
    Finset (Vn n))) (truncatedSurvivalAtEvent n k) := fun y₁ _ y₂ _ hne ↦ (by
    rw [onFun, Set.disjoint_iff]; rintro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; have hy : y₁.1 = y₂.1 := (by
      have := h1.symm.trans h2; injection this); exact hne (Subtype.ext hy)); rw [←
    measure_biUnion_finset hdisj (fun y _ ↦ mSurv n k y)]; congr 1; ext ω; simp only
    [Finset.mem_univ, iUnion_true, mem_iUnion, truncatedSurvivalAtEvent, mem_ofPred_eq]; refine ⟨fun
    ⟨_, hlt, _⟩ ↦ hlt, fun hlt ↦ ?_⟩; have hnot : ω k ∉ En n := fun hmem ↦ hlt.not_ge
    (hittingAfter_le_of_mem (Nat.zero_le k) hmem); rcases hωk : ω k with z | _
  · have hz : z ∈ Vn n := by
      by_contra hnotV; exact hnot (hωk ▸ siteState_mem_truncatedExitSet_iff.mpr hnotV)
    exact ⟨⟨z, hz⟩, hlt, rfl⟩
  · exact absurd (hωk ▸ sinkState_mem_truncatedExitSet n) hnot
/-- Equation (6) (Section 3, line 484):
$\sum_{y \in V_n} Q_n(x, y) = \mathbb{E}_x(T_n)$ for every $x \in V_n$. -/
theorem sum_occupationSeries_eq_expectedTruncatedStoppingTime (D : Set ℤ) (n : ℕ) (x : Vn n) : ∑ y :
  Vn n, Qn D n x y = ETn D n x.1 := (by
  simp_rw [occupationSeries_def]; rw [← Summable.tsum_finsetSum (fun _ _ ↦
    CompleteLattice.summable), expectedTruncatedStoppingTime_def, meanSetHittingTime_def,
    lintegral_toENNReal_eq_tsum_measure_gt _ (mHit (En n) 0)]; exact tsum_congr fun k ↦
    sum_truncatedTransitionMatrix_pow_eq_measure_gt D n k x)
/-! ### 3. Finiteness of $\mathbb{E}_x(T_n)$, Neumann series $Q_n$, and $G_n = \Delta_n^{-1}$ -/
theorem expectedTruncatedStoppingTime_of_notMem (D : Set ℤ) (n : ℕ) {x : ℤ} (hx : x ∉ Vn n) : ETn D
  n x = 0 := (tK D).meanSetHittingTime_eq_zero_of_mem mDisc (siteState_mem_truncatedExitSet_iff.mpr
  hx)
theorem expectedTruncatedStoppingTime_le_quadratic (D : Set ℤ) (n : ℕ) (x : ℤ) : ETn D n x ≤ ofR (3
  * (((n : ℝ) + 1) ^ 2 - (x : ℝ) ^ 2)) := by
  let h : ℤ → ℝ := fun z ↦ 3 * (((n : ℝ) + 1) ^ 2 - (z : ℝ) ^ 2)
  let g : WSt → ℝ≥0∞ := fun u ↦ match u with
    | .sink => 0 | .site z => if z ∈ Vn n then ofR (h z) else 0
  have hg_site (z : ℤ) (hz : -(n : ℤ) - 1 ≤ z ∧ z ≤ (n : ℤ) + 1) : g (sSt z) = ofR (h z) := (by
    dsimp only [g]; by_cases hmem : z ∈ Vn n; exacts [ (by rw [iteL hmem]), (by
      rw [iteR hmem]; rw [mem_truncatedVolume_iff] at hmem; have hbd : z = -(n : ℤ) - 1 ∨ z = (n :
        ℤ) + 1 := (by omega); have hzero : h z = 0 := (by
        rcases hbd with rfl | rfl <;> (dsimp only [h]; push_cast; ring)); rw [hzero,
        ENNReal.ofReal_zero])])
  have hstep : ∀ u ∉ En n, 1 + ∫⁻ v, g v ∂(tK D u) ≤ g u := fun u hu ↦ by
    rcases u with z | _
    · have hz : z ∈ Vn n := by
        by_contra hnot; exact hu (siteState_mem_truncatedExitSet_iff.mpr hnot)
      have hzb := mem_truncatedVolume_iff.mp hz; have h1 : (-(n : ℝ)) ≤ (z : ℝ) := (by
        exact_mod_cast hzb.1); have h2 : (z : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hzb.2); have h_le :
        (z : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := (by
        nlinarith [abs_le.mpr ⟨h1, h2⟩, abs_nonneg (z : ℝ), sq_abs (z : ℝ)]); have hm1 : 0 ≤ h (z -
        1) := (by dsimp only [h]; push_cast; nlinarith); have hp1 : 0 ≤ h (z + 1) := (by
        dsimp only [h]; push_cast; nlinarith); have hint : ∫⁻ v, g v ∂(tK D (sSt z)) ≤ i2 * ofR (h
        (z - 1)) + i2 * ofR (h (z + 1)) := (by
        have h32 : i3 ≤ 2⁻¹ := (by norm_num); by_cases hzD : z ∈ D; exacts [ (by
          rw [lintegral_trappedWalkKernel_site_of_mem hzD, hg_site (z - 1) ⟨by omega, by omega⟩,
            hg_site (z + 1) ⟨by omega, by omega⟩]; change 3⁻¹ * _ + 3⁻¹ * _ + 3⁻¹ * 0 ≤ _; rw
            [mul_zero, add_zero]; exact add_le_add (mul_le_mul_of_nonneg_right h32 zero_le)
            (mul_le_mul_of_nonneg_right h32 zero_le)), (by
          rw [lintegral_trappedWalkKernel_site_of_notMem hzD, hg_site (z - 1) ⟨by omega, by omega⟩,
            hg_site (z + 1) ⟨by omega, by omega⟩])]); have h2' : i2 = ofR (2⁻¹ : ℝ) := (by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]); rw [hg_site z ⟨by
        omega, by omega⟩]; refine (add_le_add le_rfl hint).trans ?_; rw [h2', ← ENNReal.ofReal_mul
        (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)];
        refine ENNReal.ofReal_le_ofReal ?_; dsimp only [h]; push_cast; linarith
    · exact absurd (sinkState_mem_truncatedExitSet n) hu
  have hle := (tK D).meanSetHittingTime_le_of_superharmonic mDisc (measurable_of_countable g) hstep
    (sSt x); rw [← expectedTruncatedStoppingTime_def] at hle; refine hle.trans ?_; dsimp only [g];
    split_ifs; exacts [le_rfl, zero_le]
/-- For all $D$ and $n, x$, $\mathbb{E}_x(T_n) < \infty$. -/
theorem expectedTruncatedStoppingTime_lt_top (D : Set ℤ) (n : ℕ) (x : ℤ) : ETn D n x < ⊤ :=
  (expectedTruncatedStoppingTime_le_quadratic D n x).trans_lt ENNReal.ofReal_lt_top
theorem expectedTruncatedStoppingTime_ne_top (D : Set ℤ) (n : ℕ) (x : ℤ) : ETn D n x ≠ ⊤ :=
  (expectedTruncatedStoppingTime_lt_top D n x).ne
theorem occupationSeries_lt_top (D : Set ℤ) (n : ℕ) (x y : Vn n) : Qn D n x y < ⊤ :=
  (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ y)).trans_lt
  ((sum_occupationSeries_eq_expectedTruncatedStoppingTime D n x).trans_lt
  (expectedTruncatedStoppingTime_lt_top D n x.1))
theorem occupationSeries_ne_top (D : Set ℤ) (n : ℕ) (x y : Vn n) : Qn D n x y ≠ ⊤ :=
  (occupationSeries_lt_top D n x y).ne
theorem summable_truncatedTransitionMatrix_pow (D : Set ℤ) (n : ℕ) (x y : Vn n) : Summable (fun k :
  ℕ ↦ ((Pn D n) ^ k) x y) := (by
  let g : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (((Pn D n) ^ k) x y); have hg_sum : Summable g :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (occupationSeries_ne_top D n x y); have hcoe : (fun k :
    ℕ ↦ (g k : ℝ)) = fun k ↦ ((Pn D n) ^ k) x y := funext fun k ↦ Real.coe_toNNReal _
    (truncatedTransitionMatrix_pow_nonneg D n k x y); exact hcoe ▸ NNReal.summable_coe.mpr hg_sum)
theorem occupationMatrix_nonneg (D : Set ℤ) (n : ℕ) (x y : Vn n) : 0 ≤ Qm D n x y := tsum_nonneg fun
  k ↦ truncatedTransitionMatrix_pow_nonneg D n k x y
theorem ofReal_occupationMatrix_eq_occupationSeries (D : Set ℤ) (n : ℕ) (x y : Vn n) : ofR (Qm D n x
  y) = Qn D n x y := (by
  rw [occupationMatrix_apply, occupationSeries_def, ENNReal.ofReal_tsum_of_nonneg (fun k ↦
    truncatedTransitionMatrix_pow_nonneg D n k x y) (summable_truncatedTransitionMatrix_pow D n x
    y)])
theorem one_sub_truncatedTransitionMatrix_mul_occupationMatrix (D : Set ℤ) (n : ℕ) : (1 - Pn D n) *
  Qm D n = 1 := (by
  ext x y; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]; simp_rw
    [occupationMatrix_apply, ← Summable.tsum_mul_left _ (summable_truncatedTransitionMatrix_pow D n
    _ y)]; rw [← Summable.tsum_finsetSum (fun z _ ↦ (summable_truncatedTransitionMatrix_pow D n z
    y).mul_left _)]; have hpow : (∑' k : ℕ, ∑ z : Vn n, Pn D n x z * ((Pn D n) ^ k) z y) = ∑' k : ℕ,
    ((Pn D n) ^ (k + 1)) x y := tsum_congr fun k ↦ (by rw [pow_succ', Matrix.mul_apply]); rw [hpow,
    (summable_truncatedTransitionMatrix_pow D n x y).tsum_eq_zero_add, pow_zero,
    add_sub_cancel_right])
theorem occupationMatrix_mul_one_sub_truncatedTransitionMatrix (D : Set ℤ) (n : ℕ) : Qm D n * (1 -
  Pn D n) = 1 := mul_eq_one_comm.mp (one_sub_truncatedTransitionMatrix_mul_occupationMatrix D n)
theorem truncatedGreenMatrix_eq_occupationMatrix_mul_diagonal_inv (D : Set ℤ) (n : ℕ) :
  truncatedGreenMatrix D n = Qm D n * Matrix.diagonal (fun y ↦ (vD D y.1 : ℝ)⁻¹) := (by
  ext x y; rw [truncatedGreenMatrix_apply, Matrix.mul_diagonal, div_eq_mul_inv])
/-- Left inverse identity $\Delta_n G_n = I_n$ on $V_n$ (Definition 3.2 and `\eqref{eq:G_n}`). -/
theorem truncatedLaplacian_mul_truncatedGreenMatrix (D : Set ℤ) (n : ℕ) : truncatedLaplacian D n *
  truncatedGreenMatrix D n = 1 := (by
  rw [truncatedLaplacian_eq_mul_one_sub, truncatedGreenMatrix_eq_occupationMatrix_mul_diagonal_inv,
    ← Matrix.mul_assoc, Matrix.mul_assoc (truncatedDegreeMatrix D n),
    one_sub_truncatedTransitionMatrix_mul_occupationMatrix, Matrix.mul_one, tdm_def,
    Matrix.diagonal_mul_diagonal]; ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply,
    mul_inv_cancel₀ (vertexDeg_cast_ne_zero D x.1)])
theorem truncatedGreenMatrix_mul_truncatedLaplacian (D : Set ℤ) (n : ℕ) : truncatedGreenMatrix D n *
  truncatedLaplacian D n = 1 := mul_eq_one_comm.mp (truncatedLaplacian_mul_truncatedGreenMatrix D n)
/-- The restricted Green's matrix $G_n$ equals $\Delta_n^{-1}$ (Definition 3.2, line 443). -/
theorem truncatedGreenMatrix_eq_inv (D : Set ℤ) (n : ℕ) : truncatedGreenMatrix D n =
  (truncatedLaplacian D n)⁻¹ := (Matrix.inv_eq_right_inv
  (truncatedLaplacian_mul_truncatedGreenMatrix D n)).symm
/-- For $x, y \in V_n$, `truncatedGreenENNReal D n x y` equals `ENNReal.ofReal` of the inverse
Laplacian matrix entry $\Delta_n^{-1}(x, y)$ (Definition 3.2, line 443). -/
theorem truncatedGreenENNReal_of_mem_eq_ofReal_inv (D : Set ℤ) (n : ℕ) {x y : ℤ}
    (hx : x ∈ Vn n) (hy : y ∈ Vn n) :
    Ge D n x y = ofR ((truncatedLaplacian D n)⁻¹ ⟨x, hx⟩ ⟨y, hy⟩) := by
  rw [← truncatedGreenMatrix_eq_inv D n, truncatedGreenMatrix_apply,
    truncatedGreenENNReal_of_mem D n hx hy, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.ofReal_mul (occupationMatrix_nonneg D n ⟨x, hx⟩ ⟨y, hy⟩),
    ofReal_occupationMatrix_eq_occupationSeries,
    ENNReal.ofReal_inv_of_pos (vertexDeg_cast_pos D y),
    ENNReal.ofReal_natCast]
/-! ### 4. Monotonicity in $n$, $\mathbb{E}_x(T) = \sup_n \mathbb{E}_x(T_n)$, and Proposition 3.6 -/
theorem truncatedVolume_mono : Monotone Vn := (by
  intro m n hmn x hx; rw [mem_truncatedVolume_iff] at hx ⊢; exact ⟨by omega, by omega⟩)
theorem truncatedExitSet_anti : Antitone En := (by
  intro m n hmn u hu x rfl; exact fun h ↦ hu x rfl (mem_truncatedVolume_iff.mp (truncatedVolume_mono
    hmn (mem_truncatedVolume_iff.mpr h))))
theorem sinkSet_subset_truncatedExitSet (n : ℕ) : sinkSet ⊆ En n := (by
  rintro u rfl; exact sinkState_mem_truncatedExitSet n)
theorem expectedTruncatedStoppingTime_mono (D : Set ℤ) (x : ℤ) : Monotone (fun n : ℕ ↦ ETn D n x) :=
  fun _ _ hmn ↦ (tK D).meanSetHittingTime_anti (sSt x) (truncatedExitSet_anti hmn)
theorem truncatedGreenENNReal_mono (D : Set ℤ) (x y : ℤ) : Monotone (fun n : ℕ ↦ Ge D n x y) := (by
  intro m n hmn; dsimp only; by_cases hxm : x ∈ Vn m; exacts [ (by
    by_cases hym : y ∈ Vn m; exacts [ (by
      rw [truncatedGreenENNReal_of_mem D m hxm hym, truncatedGreenENNReal_of_mem D n
        (truncatedVolume_mono hmn hxm) (truncatedVolume_mono hmn hym)]; refine
        ENNReal.div_le_div_right ?_ _; rw [occupationSeries_def, occupationSeries_def]; refine
        tsum_le_tsum fun k ↦ ?_; rw [truncatedTransitionMatrix_pow_eq_measure,
        truncatedTransitionMatrix_pow_eq_measure]; exact measure_mono fun ω ⟨hlt, hωk⟩ ↦
        ⟨hlt.trans_le (hittingAfter_apply_anti _ 0 ω (truncatedExitSet_anti hmn)), hωk⟩), (by
      rw [truncatedGreenENNReal_of_notMem_right D m x hym]; exact zero_le)]), (by
    rw [truncatedGreenENNReal_of_notMem_left D m y hxm]; exact zero_le)])
/-- Monotone convergence identity $\sum_{y \in \mathbb{Z}} G(x, y) = \sup_n \sum_{y \in V_n}
G_n(x, y)$ (Definition 3.4, line 456). -/
theorem tsum_greenFun_eq_iSup_sum_truncatedGreenENNReal (D : Set ℤ) (x : ℤ) :
    (∑' y : ℤ, greenFun D x y) = ⨆ n : ℕ, ∑ y ∈ Vn n, Ge D n x y := by
  simp_rw [greenFun_def, ← lintegral_count]
  rw [lintegral_iSup (fun _ ↦ measurable_of_countable _)
    (fun _ _ h y ↦ truncatedGreenENNReal_mono D x y h)]
  refine iSup_congr fun n ↦ ?_
  rw [lintegral_count, tsum_eq_sum fun y hy ↦ truncatedGreenENNReal_of_notMem_right D n x hy]
/-- **Definition 3.4 (global Green's function sum form, line 456)**: the model is non-critical
iff $\sum_{y \in \mathbb{Z}} G(x, y) < \infty$ for every $x \in \mathbb{Z}$. -/
theorem isNonCritical_iff_tsum_greenFun_lt_top (D : Set ℤ) :
    IsNonCritical D ↔ ∀ x : ℤ, (∑' y : ℤ, greenFun D x y) < ⊤ := by
  simp_rw [isNonCritical_iff, tsum_greenFun_eq_iSup_sum_truncatedGreenENNReal]
private lemma toENN_coe (m : ℕ) : ENat.toENNReal (m : WithTop ℕ) = (m : ℝ≥0∞) := ENat.toENNReal_coe
  m
private lemma toENN_le_iSup {t : WithTop ℕ} {f : ℕ → WithTop ℕ} (h : ∀ k : ℕ, (k : WithTop ℕ) < t →
  ∃ N : ℕ, ((k + 1 : ℕ) : WithTop ℕ) ≤ f N) : ENat.toENNReal t ≤ ⨆ n : ℕ, ENat.toENNReal (f n) :=
  (by rcases eq_or_ne t ⊤ with rfl | ht; exacts [ (by
        rw [show ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ from ENat.toENNReal_top, top_le_iff,
          iSup_eq_top]; intro b hb; obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne; obtain ⟨N, hN⟩ :=
          h k (WithTop.coe_lt_top k); refine ⟨N, hk.trans_le ((le_self_add : (k : ℝ≥0∞) ≤ (k : ℝ≥0∞)
          + 1).trans ?_)⟩; rw [show (k : ℝ≥0∞) + 1 = ((k + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl, ←
          toENN_coe]; exact ENat.toENNReal_mono hN), (by
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ht; have htm : ENat.toENNReal t = (m : ℝ≥0∞)
          := hm ▸ toENN_coe m; rw [htm]; rcases eq_or_ne m 0 with rfl | hm0; exacts [ (by simp), (by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0; obtain ⟨N, hN⟩ := h k (hm ▸
            WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)); rw [← toENN_coe]; exact le_iSup_of_le N
            (ENat.toENNReal_mono hN))])])
theorem iSup_hittingAfter_truncatedExitSet_eq (ω : ℕ → WSt) : (⨆ n : ℕ, ENat.toENNReal (hitA (fun m
  ω ↦ ω m) (En n) 0 ω)) = ENat.toENNReal (hitA (fun m ω ↦ ω m) sinkSet 0 ω) := by
  apply le_antisymm
  · exact iSup_le fun n ↦ ENat.toENNReal_mono (hittingAfter_apply_anti _ 0 ω
      (sinkSet_subset_truncatedExitSet n))
  · refine toENN_le_iSup fun k hk ↦ ?_
    let coordAbs : ℕ → ℕ := fun j ↦ match ω j with | .sink => 0 | .site z => z.natAbs
    let N : ℕ := ∑ j ∈ Finset.range (k + 1), coordAbs j; refine ⟨N, ?_⟩; by_contra hnot; rw [not_le]
      at hnot
    have hle : hitA (fun m ω ↦ ω m) (En N) 0 ω ≤ (k : WithTop ℕ) := by
      induction h : hitA (fun m ω ↦ ω m) (En N) 0 ω using WithTop.recTopCoe with
      | top => rw [h] at hnot; exact absurd le_top hnot.not_ge
      | coe m =>
        rw [h] at hnot; exact WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp
          hnot))
    obtain ⟨j, ⟨_, hjk⟩, hjExit⟩ := (hittingAfter_le_iff (i := k)).mp hle; have hnotSink : ω j ∉
      sinkSet := fun hS ↦ hk.not_ge (hittingAfter_le_of_mem (Nat.zero_le j) hS |>.trans
      (WithTop.coe_le_coe.mpr hjk)); rcases hωj : ω j with z | _
    · have hz_le : z.natAbs ≤ N := by
        have hcj : coordAbs j = z.natAbs := (by simp [coordAbs, hωj]); rw [← hcj]; exact
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hzV : z ∈ Vn N := mem_truncatedVolume_iff.mpr ⟨by omega, by omega⟩; have hjSite : sSt z ∈
        En N := (by simpa [hωj] using hjExit); exact (siteState_mem_truncatedExitSet_iff.mp hjSite)
        hzV
    · exact hnotSink (hωj ▸ sinkState_mem_sinkSet)
/-- Monotone convergence (`\eqref{eq:limET_n}`): $\mathbb{E}_x(T) = \sup_n \mathbb{E}_x(T_n)$. -/
theorem expectedStoppingTime_eq_iSup_expectedTruncatedStoppingTime (D : Set ℤ) (x : ℤ) : ET D x = ⨆
  n : ℕ, ETn D n x := (by
  rw [expectedStoppingTime_def, meanSetHittingTime_def]; simp_rw [←
    iSup_hittingAfter_truncatedExitSet_eq, expectedTruncatedStoppingTime_def,
    meanSetHittingTime_def]; exact lintegral_iSup (fun n ↦ mENN.comp (mHit (En n) 0)) (fun m n hmn ω
    ↦ ENat.toENNReal_mono (hittingAfter_apply_anti _ 0 ω (truncatedExitSet_anti hmn))))
theorem one_third_mul_expectedTruncatedStoppingTime_le_sum_truncatedGreenENNReal (D : Set ℤ) (n : ℕ)
  (x : ℤ) : i3 * ETn D n x ≤ ∑ y ∈ Vn n, Ge D n x y := (by
  by_cases hx : x ∈ Vn n; exacts [ (by
    rw [← sum_occupationSeries_eq_expectedTruncatedStoppingTime D n ⟨x, hx⟩, Finset.mul_sum, ←
      Finset.sum_attach (Vn n)]; refine Finset.sum_le_sum fun y _ ↦ ?_; rw
      [truncatedGreenENNReal_of_mem D n hx y.2, div_eq_mul_inv, mul_comm i3]; exact mul_le_mul_right
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast vertexDeg_le_three D y.1)) _), (by
    simp [expectedTruncatedStoppingTime_of_notMem D n hx, truncatedGreenENNReal_of_notMem_left D n _
      hx])])
theorem sum_truncatedGreenENNReal_le_one_half_mul_expectedTruncatedStoppingTime (D : Set ℤ) (n : ℕ)
  (x : ℤ) : ∑ y ∈ Vn n, Ge D n x y ≤ i2 * ETn D n x := (by
  by_cases hx : x ∈ Vn n; exacts [ (by
    rw [← sum_occupationSeries_eq_expectedTruncatedStoppingTime D n ⟨x, hx⟩, Finset.mul_sum, ←
      Finset.sum_attach (Vn n)]; refine Finset.sum_le_sum fun y _ ↦ ?_; rw
      [truncatedGreenENNReal_of_mem D n hx y.2, div_eq_mul_inv, mul_comm i2]; exact mul_le_mul_right
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast two_le_vertexDeg D y.1)) _), (by
    simp [expectedTruncatedStoppingTime_of_notMem D n hx, truncatedGreenENNReal_of_notMem_left D n _
      hx])])
/-- **Proposition 3.6** (Section 3, line 507): the dissipative Abelian sandpile model with trap
set $D \subseteq \mathbb{Z}$ is non-critical iff $\mathbb{E}_x(T) < \infty$ for all $x$. -/
theorem isNonCritical_iff_forall_expectedStoppingTime_lt_top (D : Set ℤ) : IsNonCritical D ↔ ∀ x :
  ℤ, ET D x < ⊤ := (by
  rw [isNonCritical_iff]; refine forall_congr' fun x ↦ ?_; have hle1 : i3 * ET D x ≤ ⨆ n : ℕ, ∑ y ∈
    Vn n, Ge D n x y := (by
    rw [expectedStoppingTime_eq_iSup_expectedTruncatedStoppingTime, ENNReal.mul_iSup]; exact
      iSup_mono fun n ↦ one_third_mul_expectedTruncatedStoppingTime_le_sum_truncatedGreenENNReal D n
      x); have hle2 : (⨆ n : ℕ, ∑ y ∈ Vn n, Ge D n x y) ≤ i2 * ET D x := (by
    rw [expectedStoppingTime_eq_iSup_expectedTruncatedStoppingTime, ENNReal.mul_iSup]; exact
      iSup_mono fun n ↦ sum_truncatedGreenENNReal_le_one_half_mul_expectedTruncatedStoppingTime D n
      x); refine ⟨fun hlt ↦ ?_, fun hlt ↦ hle2.trans_lt (ENNReal.mul_lt_top (by norm_num) hlt)⟩;
    have hmul_lt : i3 * ET D x < ⊤ := hle1.trans_lt hlt; by_contra htop; rw [not_lt, top_le_iff]
    at htop; rw [htop, ENNReal.mul_top (by norm_num : i3 ≠ 0)] at hmul_lt; exact lt_irrefl ⊤
    hmul_lt)
theorem isCritical_iff_exists_expectedStoppingTime_eq_top (D : Set ℤ) : IsCritical D ↔ ∃ x : ℤ, ET D
  x = ⊤ := (by rw [isCritical_iff, isNonCritical_iff_forall_expectedStoppingTime_lt_top,
                 not_forall]; exact exists_congr fun _ ↦ (by rw [not_lt, top_le_iff]))
/-! ### 5. Section 4.1: First-step system (8), Theorem 2.1, and Proposition 4.3 (finite traps) -/
theorem expectedStoppingTime_eq_inv_vertexDeg_mul (D : Set ℤ) (x : ℤ) : ET D x = (vD D x : ℝ≥0∞)⁻¹ *
  ET D (x - 1) + (vD D x : ℝ≥0∞)⁻¹ * ET D (x + 1) + 1 := (by
  rw [expectedStoppingTime_def, (tK D).meanSetHittingTime_eq_one_add_lintegral mDisc
    (siteState_notMem_sinkSet x), add_comm 1]; congr 1; have hsink : (tK D).meanSetHittingTime
    sinkSet kSt = 0 := (tK D).meanSetHittingTime_eq_zero_of_mem mDisc sinkState_mem_sinkSet;
    by_cases hx : x ∈ D; exacts [ (by
    rw [lintegral_trappedWalkKernel_site_of_mem hx, hsink, mul_zero, add_zero, vertexDeg_of_mem hx,
      Nat.cast_ofNat]; rfl), (by
    rw [lintegral_trappedWalkKernel_site_of_notMem hx, vertexDeg_of_notMem hx, Nat.cast_ofNat];
      rfl)])
theorem expectedStoppingTime_eq_of_notMem {D : Set ℤ} {x : ℤ} (hx : x ∉ D) : ET D x = i2 * ET D (x -
  1) + i2 * ET D (x + 1) + 1 := (by
  simpa [vertexDeg_of_notMem hx] using expectedStoppingTime_eq_inv_vertexDeg_mul D x)
theorem expectedStoppingTime_eq_of_mem {D : Set ℤ} {x : ℤ} (hx : x ∈ D) : ET D x = i3 * ET D (x - 1)
  + i3 * ET D (x + 1) + 1 := (by
  simpa [vertexDeg_of_mem hx] using expectedStoppingTime_eq_inv_vertexDeg_mul D x)
theorem expectedStoppingTime_sub_one_lt_top {D : Set ℤ} {x : ℤ} (hx : ET D x < ⊤) : ET D (x - 1) < ⊤
  := (by have hinv_ne : (vD D x : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (vertexDeg_ennreal_ne_top D
           x); have hlt : (vD D x : ℝ≥0∞)⁻¹ * ET D (x - 1) < ⊤ := ((le_self_add.trans
           le_self_add).trans (expectedStoppingTime_eq_inv_vertexDeg_mul D x).symm.le).trans_lt hx;
           by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hinv_ne]
           at hlt; exact lt_irrefl ⊤ hlt)
theorem expectedStoppingTime_add_one_lt_top {D : Set ℤ} {x : ℤ} (hx : ET D x < ⊤) : ET D (x + 1) < ⊤
  := (by have hinv_ne : (vD D x : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (vertexDeg_ennreal_ne_top D
           x); have hlt : (vD D x : ℝ≥0∞)⁻¹ * ET D (x + 1) < ⊤ := ((le_add_self.trans
           le_self_add).trans (expectedStoppingTime_eq_inv_vertexDeg_mul D x).symm.le).trans_lt hx;
           by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hinv_ne]
           at hlt; exact lt_irrefl ⊤ hlt)
theorem expectedStoppingTime_lt_top_of_lt_top {D : Set ℤ} {x₀ : ℤ} (hx₀ : ET D x₀ < ⊤) (x : ℤ) : ET
  D x < ⊤ := by
  have hadd (k : ℕ) : ET D (x₀ + (k : ℤ)) < ⊤ := Nat.rec (by simpa using hx₀) (fun k ih ↦ (show x₀ +
    ((k + 1 : ℕ) : ℤ) = (x₀ + (k : ℤ)) + 1 by
      omega) ▸ expectedStoppingTime_add_one_lt_top ih) k
  have hsub (k : ℕ) : ET D (x₀ - (k : ℤ)) < ⊤ := Nat.rec (by simpa using hx₀) (fun k ih ↦ (show x₀ -
    ((k + 1 : ℕ) : ℤ) = (x₀ - (k : ℤ)) - 1 by
      omega) ▸ expectedStoppingTime_sub_one_lt_top ih) k
  by_cases hle : x₀ ≤ x; exacts [ (by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle); exact (show x = x₀ + (k : ℤ) by
      omega) ▸ hadd k), (by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hle)); exact (show x =
      x₀ - (k : ℤ) by omega) ▸ hsub k)]
theorem forall_expectedStoppingTime_eq_top_iff_exists (D : Set ℤ) : (∀ x : ℤ, ET D x = ⊤) ↔ (∃ x :
  ℤ, ET D x = ⊤) := (by
  refine ⟨fun h ↦ ⟨0, h 0⟩, fun ⟨x₀, hx₀⟩ x ↦ ?_⟩; by_contra hne; exact
    (expectedStoppingTime_lt_top_of_lt_top (lt_top_iff_ne_top.mpr hne) x₀).ne hx₀)
/-- **Theorem 2.1 (`\label{thm:equivalencewalk}`, Section 2, line 210 & Section 4.1, line 583)**:
the model is critical iff $\mathbb{E}_x(T) = \infty$ for every $x \in \mathbb{Z}$. -/
theorem isCritical_iff_forall_expectedStoppingTime_eq_top (D : Set ℤ) : IsCritical D ↔ ∀ x : ℤ, ET D
  x = ⊤ := (isCritical_iff_exists_expectedStoppingTime_eq_top D).trans
  (forall_expectedStoppingTime_eq_top_iff_exists D).symm
theorem isNonCritical_iff_exists_expectedStoppingTime_lt_top (D : Set ℤ) : IsNonCritical D ↔ ∃ x :
  ℤ, ET D x < ⊤ := (by
  rw [isNonCritical_iff_forall_expectedStoppingTime_lt_top]; exact ⟨fun h ↦ ⟨0, h 0⟩, fun ⟨x₀, hx₀⟩
    x ↦ expectedStoppingTime_lt_top_of_lt_top hx₀ x⟩)
/-- **Proposition 4.3** (line 593): if $D$ is finite, $\mathbb{E}_x(T) = \infty$. -/
theorem expectedStoppingTime_eq_top_of_finite {D : Set ℤ} (hD : D.Finite) (x : ℤ) : ET D x = ⊤ := by
  by_contra hne; have hfin : ∀ z : ℤ, ET D z < ⊤ := expectedStoppingTime_lt_top_of_lt_top
    (lt_top_iff_ne_top.mpr hne); let E : ℤ → ℝ := fun z ↦ (ET D z).toReal; have hE_nonneg : ∀ z : ℤ,
    0 ≤ E z := fun _ ↦ ENNReal.toReal_nonneg; obtain ⟨M, hM⟩ := hD.bddAbove; let x₀ : ℤ := M + 1;
    have hnotMem : ∀ z : ℤ, x₀ ≤ z → z ∉ D := fun z hz hzD ↦ (by have := hM hzD; omega); have hstep
    : ∀ z : ℤ, x₀ ≤ z → E (z + 1) - E z = E z - E (z - 1) - 2 := fun z hz ↦ (by
    have heq := expectedStoppingTime_eq_of_notMem (hnotMem z hz); have h1 : i2 * ET D (z - 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (hfin (z - 1)).ne; have h2 : i2 * ET D (z + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (hfin (z + 1)).ne; have hreal := congrArg ENNReal.toReal heq;
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ENNReal.one_ne_top,
      ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_one] at hreal; change E z = 2⁻¹ * E (z - 1) + 2⁻¹ * E (z
      + 1) + 1 at hreal; linarith); let d₀ : ℝ := E x₀ - E (x₀ - 1)
  have hdiff (k : ℕ) : E (x₀ + (k : ℤ)) - E (x₀ + (k : ℤ) - 1) = d₀ - 2 * (k : ℝ) := Nat.rec (by
    dsimp only [d₀]; simp) (fun k ih ↦ by
      have h1 : x₀ + ((k + 1 : ℕ) : ℤ) = (x₀ + (k : ℤ)) + 1 := (by omega); have h2 : x₀ + ((k + 1 :
        ℕ) : ℤ) - 1 = x₀ + (k : ℤ) := (by omega); rw [h2, h1, hstep (x₀ + (k : ℤ)) (by omega), ih];
        push_cast; ring) k
  have hquad (k : ℕ) : E (x₀ + (k : ℤ)) = -(k : ℝ) ^ 2 + (d₀ - 1) * (k : ℝ) + E x₀ := Nat.rec (by
    simp) (fun k ih ↦ by
      have h1 : x₀ + ((k + 1 : ℕ) : ℤ) - 1 = x₀ + (k : ℤ) := (by omega); have hd := hdiff (k + 1);
        rw [h1] at hd; have hEsucc : E (x₀ + ((k + 1 : ℕ) : ℤ)) = E (x₀ + (k : ℤ)) + (d₀ - 2 * ((k +
        1 : ℕ) : ℝ)) := (by linarith); rw [hEsucc, ih]; push_cast; ring) k
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (|d₀ - 1| + E x₀ + 1)); have hk1 : (1 : ℝ) < (k : ℝ) :=
    (le_max_left _ _).trans_lt hk; have hk2 : |d₀ - 1| + E x₀ + 1 < (k : ℝ) := (le_max_right _
    _).trans_lt hk; have hneg : E (x₀ + (k : ℤ)) < 0 := (by
    rw [hquad k]; nlinarith [le_abs_self (d₀ - 1), hE_nonneg x₀]); exact hneg.not_ge (hE_nonneg (x₀
    + (k : ℤ)))
theorem isCritical_of_finite {D : Set ℤ} (hD : D.Finite) : IsCritical D :=
  (isCritical_iff_forall_expectedStoppingTime_eq_top D).mpr (expectedStoppingTime_eq_top_of_finite
  hD)
/-! ### 6. Propositions 2.20 & 4.1: Decorrelation Coupling and Monotonicity -/
/-- Number of visits of $u : \mathbb{N} \to \mathbb{Z}$ to $D$ strictly before time $n$. -/
noncomputable def trapVisitCountBefore (D : Set ℤ) (u : ℕ → ℤ) (n : ℕ) : ℕ := (by
  exact ((Finset.range n).filter (fun k ↦ u k ∈ D)).card)
@[simp] theorem trapVisitCountBefore_zero (D : Set ℤ) (u : ℕ → ℤ) : trapVisitCountBefore D u 0 = 0
  := (by simp [trapVisitCountBefore])
theorem trapVisitCountBefore_succ (D : Set ℤ) (u : ℕ → ℤ) (n : ℕ) [Decidable (u n ∈ D)] :
  trapVisitCountBefore D u (n + 1) = trapVisitCountBefore D u n + if u n ∈ D then 1 else 0 := (by
  simp only [trapVisitCountBefore, Finset.range_add_one, Finset.filter_insert]; split_ifs with h;
    exacts [ (by rw [Finset.card_insert_of_notMem (by simp), add_comm]), (by rw [add_zero])])
theorem trapVisitCountBefore_mono_time (D : Set ℤ) (u : ℕ → ℤ) : Monotone (trapVisitCountBefore D u)
  := fun _ _ hmn ↦ (by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn)))
/-- Decorrelated random walk $V_n$ (Proposition 4.1, lines 538–543). -/
noncomputable def decorrelatedWalk (D : Set ℤ) (u : ℕ → ℤ) (N : ℕ) (n : ℕ) : WSt := if
  trapVisitCountBefore D u n < N then sSt (u n) else kSt
theorem decorrelatedWalk_eq_siteState_iff {D : Set ℤ} {u : ℕ → ℤ} {N k : ℕ} {x : ℤ} :
  decorrelatedWalk D u N k = sSt x ↔ trapVisitCountBefore D u k < N ∧ u k = x := (by
  rw [decorrelatedWalk]; by_cases h : trapVisitCountBefore D u k < N; exacts [ (by
    rw [iteL h]; exact ⟨fun heq ↦ ⟨h, by injection heq⟩, fun ⟨_, heq⟩ ↦ heq ▸ rfl⟩), (by
    rw [iteR h]; exact ⟨fun heq ↦ (by nomatch heq), fun ⟨hlt, _⟩ ↦ absurd hlt h⟩)])
theorem decorrelatedWalk_eq_sinkState_iff {D : Set ℤ} {u : ℕ → ℤ} {N k : ℕ} : decorrelatedWalk D u N
  k = kSt ↔ N ≤ trapVisitCountBefore D u k := (by
  rw [decorrelatedWalk]; by_cases h : trapVisitCountBefore D u k < N; exacts [ (by
    rw [iteL h]; exact ⟨fun heq ↦ (by nomatch heq), fun hle ↦ absurd h (not_lt.mpr hle)⟩), (by
    rw [iteR h]; exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩)])
/-- Stopping time $T = \inf\{n \ge 0 : V_n = s\}$ of `decorrelatedWalk`. -/
noncomputable def decorrelatedStoppingTime (D : Set ℤ) (u : ℕ → ℤ) (N : ℕ) : WithTop ℕ := hitA (fun
  n (p : (ℕ → ℤ) × ℕ) ↦ decorrelatedWalk D p.1 p.2 n) sinkSet 0 (u, N)
theorem trapVisitCountBefore_mono {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (u : ℕ → ℤ) (n : ℕ) :
  trapVisitCountBefore D₁ u n ≤ trapVisitCountBefore D₂ u n := (by
  exact Finset.card_le_card fun k hk ↦ (by
    simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hD hk.2⟩))
/-- **Proposition 2.20 (pathwise coupling monotonicity, Section 2.2, line 392)**. -/
theorem decorrelatedStoppingTime_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (u : ℕ → ℤ) (N : ℕ) :
  decorrelatedStoppingTime D₂ u N ≤ decorrelatedStoppingTime D₁ u N := by
  induction h1 : decorrelatedStoppingTime D₁ u N using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    rw [decorrelatedStoppingTime, hittingAfter_le_iff (i := m)]; obtain ⟨j, hj, hsink⟩ :=
      (hittingAfter_le_iff (i := m)).mp h1.le; refine ⟨j, hj, ?_⟩; change decorrelatedWalk D₁ u N j
      = kSt at hsink; change decorrelatedWalk D₂ u N j = kSt; rw [decorrelatedWalk_eq_sinkState_iff]
      at hsink ⊢; exact hsink.trans (trapVisitCountBefore_mono hD u j)
theorem vertexDeg_mono {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (x : ℤ) : vD D₁ x ≤ vD D₂ x := (by
  by_cases hx : x ∈ D₁; exacts [ (by simp [hx, hD hx]), (by simp [hx, two_le_vertexDeg D₂ x])])
theorem truncatedTransitionMatrix_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (n : ℕ) (x y : Vn n) : Pn D₂ n
  x y ≤ Pn D₁ n x y := (by
  rw [truncatedTransitionMatrix_apply, truncatedTransitionMatrix_apply]; split_ifs; exacts [ (by
    exact inv_anti₀ (vertexDeg_cast_pos D₁ x.1) (Nat.cast_le.mpr (vertexDeg_mono hD x.1))), (by
    exact le_rfl)])
theorem truncatedTransitionMatrix_pow_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (n k : ℕ) (x y : Vn n) :
  ((Pn D₂ n) ^ k) x y ≤ ((Pn D₁ n) ^ k) x y := Nat.rec (fun _ ↦ by simp) (fun k ih x ↦ by
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_le_sum fun z _ ↦
      mul_le_mul (truncatedTransitionMatrix_anti hD n x z) (ih z)
      (truncatedTransitionMatrix_pow_nonneg D₂ n k z y) (truncatedTransitionMatrix_nonneg D₁ n x z))
    k x
theorem occupationSeries_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (n : ℕ) (x y : Vn n) : Qn D₂ n x y ≤ Qn
  D₁ n x y := tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (truncatedTransitionMatrix_pow_anti hD n
  k x y)
theorem expectedTruncatedStoppingTime_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (n : ℕ) (x : ℤ) : ETn D₂ n
  x ≤ ETn D₁ n x := (by
  by_cases hx : x ∈ Vn n; exacts [ (by
    rw [← sum_occupationSeries_eq_expectedTruncatedStoppingTime D₂ n ⟨x, hx⟩, ←
      sum_occupationSeries_eq_expectedTruncatedStoppingTime D₁ n ⟨x, hx⟩]; exact Finset.sum_le_sum
      fun y _ ↦ occupationSeries_anti hD n ⟨x, hx⟩ y), (by
    simp [expectedTruncatedStoppingTime_of_notMem D₂ n hx])])
/-- **Proposition 2.20**: $D_1 \subseteq D_2$, $\mathbb{E}_x(T_{D_2}) \le \mathbb{E}_x(T_{D_1})$. -/
theorem expectedStoppingTime_anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (x : ℤ) : ET D₂ x ≤ ET D₁ x := (by
  rw [expectedStoppingTime_eq_iSup_expectedTruncatedStoppingTime,
    expectedStoppingTime_eq_iSup_expectedTruncatedStoppingTime]; exact iSup_mono fun n ↦
    expectedTruncatedStoppingTime_anti hD n x)
theorem IsNonCritical.mono {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (h : IsNonCritical D₁) : IsNonCritical D₂
  := (by rw [isNonCritical_iff_forall_expectedStoppingTime_lt_top] at h ⊢; exact fun x ↦
           (expectedStoppingTime_anti hD x).trans_lt (h x))
theorem IsCritical.anti {D₁ D₂ : Set ℤ} (hD : D₁ ⊆ D₂) (h : IsCritical D₂) : IsCritical D₁ := fun h₁
  ↦ h (h₁.mono hD)
/-- Geometric probability measure on $\mathbb{Z}_{>0}$ with parameter $1/3$. -/
noncomputable def geomOneThirdMeasure : Measure ℕ := Measure.sum fun j : ℕ ↦ (p23 ^ j * i3) • mDirac
  (j + 1)
@[simp] theorem geomOneThirdMeasure_singleton_zero : geomOneThirdMeasure {0} = 0 := (by
  simp [geomOneThirdMeasure])
@[simp] theorem geomOneThirdMeasure_singleton_succ (k : ℕ) : geomOneThirdMeasure {k + 1} = p23 ^ k *
  i3 := (by rw [geomOneThirdMeasure, Measure.sum_apply _ (mSing _), tsum_eq_single k]; exacts [ (by
              simp), (by intro j hj; simp [hj])])
theorem geomOneThirdMeasure_Ioi (k : ℕ) : geomOneThirdMeasure {N : ℕ | k < N} = p23 ^ k := by
  have h1 : (2 : ℝ≥0∞) / 3 + i3 = 1 := (by
    rw [div_eq_mul_inv, show (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ by ring, ENNReal.mul_inv_cancel (by
      norm_num) (by norm_num)]); refine Nat.rec ?_ (fun k ih ↦ ?_) k
  · rw [geomOneThirdMeasure, Measure.sum_apply _ mDisc, pow_zero]; have hcongr : (fun j : ℕ ↦ ((p23
      ^ j * 3⁻¹) • mDirac (j + 1)) {N : ℕ | 0 < N}) = fun j : ℕ ↦ p23 ^ j * 3⁻¹ := (by
      ext j; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ mDisc, indicator_of_mem
        (Nat.succ_pos j), Pi.one_apply, mul_one]); rw [hcongr, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]; have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞) / 3 = i3 := (by
      rw [← h1, ENNReal.add_sub_cancel_left (ENNReal.div_ne_top (by norm_num) (by norm_num))]); rw
      [hsub, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · have hunion : {N : ℕ | k < N} = {k + 1} ∪ {N : ℕ | k + 1 < N} := by
      ext N; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]; omega
    have hdisj : Disjoint ({k + 1} : Set ℕ) {N : ℕ | k + 1 < N} := (by
      rw [disjoint_singleton_left]; simp); rw [hunion, measure_union hdisj mDisc,
      geomOneThirdMeasure_singleton_succ] at ih; have hsplit : p23 ^ k = p23 ^ k * 3⁻¹ + p23 ^ (k +
      1) := (by rw [pow_succ, ← mul_add, add_comm i3, h1, mul_one]); have hne : p23 ^ k * i3 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))) (by
      norm_num); exact (WithTop.add_left_inj hne).mp (ih.trans hsplit)
instance instIsProbabilityMeasureGeomOneThirdMeasure : IsProbabilityMeasure geomOneThirdMeasure :=
  (by refine ⟨?_⟩; have huniv : (univ : Set ℕ) = {0} ∪ {N : ℕ | 0 < N} := (by
        ext N; simp only [mem_univ, mem_union, mem_singleton_iff, mem_ofPred_eq, true_iff]; omega);
        have hdisj : Disjoint ({0} : Set ℕ) {N : ℕ | 0 < N} := (by
        rw [disjoint_singleton_left]; simp); rw [huniv, measure_union hdisj mDisc,
        geomOneThirdMeasure_singleton_zero, geomOneThirdMeasure_Ioi 0, pow_zero, zero_add])
/-- Transition kernel of the 1D simple symmetric random walk on $\mathbb{Z}$. -/
noncomputable def srwKernel : Kernel ℤ ℤ := integerWalk ⟨1 / 2, by norm_num, by norm_num⟩
instance instIsMarkovKernelSrwKernel : IsMarkovKernel srwKernel := inferInstanceAs (IsMarkovKernel
  (integerWalk _))
/-- Path-space law of the simple symmetric random walk on $\mathbb{Z}$ started at $x_0$. -/
noncomputable def srwLaw (x₀ : ℤ) : Measure (ℕ → ℤ) := mcLaw (mDirac x₀) srwKernel
instance instIsProbabilityMeasureSrwLaw (x₀ : ℤ) : IsProbabilityMeasure (srwLaw x₀) :=
  inferInstanceAs (IsProbabilityMeasure (mcLaw (mDirac x₀) srwKernel))
theorem srwKernel_singleton (x y : ℤ) : srwKernel x {y} = if Nb x y then i2 else 0 := (by
  have hhalf : ofR (1 / 2 : ℝ) = i2 := (by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]); by_cases h1 : y
    = x + 1; exacts [ (by
    subst h1; have hnb : Nb x (x + 1) := Or.inl rfl; rw [iteL hnb, srwKernel,
      integerWalk_apply_add_one, hhalf]), (by
    by_cases h2 : y = x - 1; exacts [ (by
      subst h2; have hnb : Nb x (x - 1) := Or.inr rfl; rw [iteL hnb, srwKernel,
        integerWalk_apply_sub_one]; norm_num [hhalf]), (by
      have hnb : ¬ Nb x y := (by rw [isIntNeighbor_iff]; tauto); rw [iteR hnb, srwKernel,
        integerWalk_apply, bernoulliMeasure_apply_of_notMem_of_notMem _ (mSing y)
        (mem_singleton_iff.not.mpr (Ne.symm h1)) (mem_singleton_iff.not.mpr (Ne.symm h2))])])])
private lemma dirac_ws (a b : WSt) : (mDirac a : Measure WSt) {b} = if b = a then 1 else 0 := (by
  rw [Measure.dirac_apply' _ mDisc]; by_cases h : b = a <;> simp [h])
private lemma dirac_sa (x y : ℤ) : (mDirac (sSt (x - 1)) : Measure WSt) {sSt y} + (mDirac (sSt (x +
  1)) : Measure WSt) {sSt y} = if Nb x y then 1 else 0 := by
  by_cases h1 : y = x + 1 <;> by_cases h2 : y = x - 1 <;>
    simp [h1, h2, show x + 1 ≠ x - 1 by omega]
theorem trappedWalkKernel_site_site_singleton (D : Set ℤ) (x y : ℤ) [Decidable (x ∈ D)] : tK D (sSt
  x) {sSt y} = srwKernel x {y} * (if x ∈ D then (2 : ℝ≥0∞) / 3 else 1) := (by
  rw [trappedWalkKernel_apply, srwKernel_singleton]; have h23 : i2 * p23 = 3⁻¹ := (by
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]);
    have hsink : sSt y ≠ kSt := fun h ↦ (by nomatch h); by_cases hx : x ∈ D; exacts [ (by
    rw [trappedWalkMeasure_site_of_mem hx, iteL hx, add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, dirac_ws kSt, iteR hsink, mul_zero,
      add_zero, ← mul_add, dirac_sa]; split_ifs <;> simp [h23]), (by
    rw [trappedWalkMeasure_site_of_notMem hx, iteR hx, mul_one, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_add, dirac_sa]; split_ifs <;> simp)])
theorem trappedWalkKernel_site_sink_singleton (D : Set ℤ) (x : ℤ) [Decidable (x ∈ D)] : tK D (sSt x)
  {kSt} = if x ∈ D then i3 else 0 := (by
  rw [trappedWalkKernel_apply]; by_cases hx : x ∈ D; exacts [ (by
    rw [trappedWalkMeasure_site_of_mem hx, iteL hx]; simp), (by
    rw [trappedWalkMeasure_site_of_notMem hx, iteR hx]; simp)])
theorem trappedWalkKernel_sink_singleton (D : Set ℤ) (u : WSt) : tK D kSt {u} = if u = kSt
  then 1 else 0 := (by rw [trappedWalkKernel_apply, trappedWalkMeasure_sink, dirac_ws])
private noncomputable def fTC (D : Set ℤ) {n : ℕ} (z : Fin (n + 1) → ℤ) : ℕ := (by
  exact ((Finset.univ : Finset (Fin n)).filter (fun i ↦ z i.castSucc ∈ D)).card)
private lemma tC_eq_f {D : Set ℤ} {n : ℕ} {u : ℕ → ℤ} {z : Fin (n + 1) → ℤ} (h : ∀ i : Fin (n + 1),
  u i.1 = z i) : trapVisitCountBefore D u n = fTC D z := by
  dsimp only [trapVisitCountBefore, fTC]; symm
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_range.mpr i.2, (h i.castSucc).symm ▸ hi.2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext heq)
    (fun k hk ↦ (by
      rw [Finset.mem_filter, Finset.mem_range] at hk; exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h (Fin.castSucc ⟨k, hk.1⟩) ▸ hk.2⟩, rfl⟩))
private lemma prod_t_site (D : Set ℤ) {n : ℕ} (z : Fin (n + 1) → ℤ) : ∏ i : Fin n, tK D (sSt (z
  i.castSucc)) {sSt (z i.succ)} = (∏ i : Fin n, srwKernel (z i.castSucc) {z i.succ}) * p23 ^ (fTC D
  z) := by
  simp_rw [trappedWalkKernel_site_site_singleton]; rw [Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl
private lemma mDec (D : Set ℤ) (n : ℕ) : Measurable (fun p : (ℕ → ℤ) × ℕ ↦ decorrelatedWalk D p.1
  p.2 n) := (by have hcount : Measurable (fun u : ℕ → ℤ ↦ trapVisitCountBefore D u n) := (by
                  have hfactor : (fun u : ℕ → ℤ ↦ trapVisitCountBefore D u n) = (fTC D) ∘ (fun u : ℕ
                    → ℤ ↦ fun i : Fin (n + 1) ↦ u i.1) := funext fun u ↦ tC_eq_f (fun _ ↦ rfl); rw
                    [hfactor]; exact (measurable_of_countable _).comp (by fun_prop)); have hcond :
                  MeasurableSet {p : (ℕ → ℤ) × ℕ | trapVisitCountBefore D p.1 n < p.2} := (mDisc :
                  MeasurableSet {q : ℕ × ℕ | q.1 < q.2}).preimage ((hcount.comp
                  measurable_fst).prodMk measurable_snd); exact Measurable.ite hcond
                  ((measurable_of_countable sSt).comp ((measurable_pi_apply n).comp measurable_fst))
                  measurable_const)
private noncomputable abbrev cLaw (x₀ : ℤ) : Measure ((ℕ → ℤ) × ℕ) := (srwLaw x₀).prod
  geomOneThirdMeasure
private noncomputable abbrev dPref (D : Set ℤ) (m : ℕ) (p : (ℕ → ℤ) × ℕ) (i : Fin m) : WSt :=
  decorrelatedWalk D p.1 p.2 i.1
private abbrev fPref (S : Type*) (m : ℕ) (ω : ℕ → S) (i : Fin m) : S := ω i.1
private lemma mDecP (D : Set ℤ) (m : ℕ) : Measurable (dPref D m) := measurable_pi_iff.mpr fun i ↦
  mDec D i.1
private lemma dirac_i_s (x₀ z₀ : ℤ) : (mDirac x₀ : Measure ℤ) {z₀} = (mDirac (sSt x₀) : Measure WSt)
  {sSt z₀} := (by
  rw [Measure.dirac_apply' _ mDisc, Measure.dirac_apply' _ mDisc]; by_cases h0 : z₀ = x₀ <;> simp
    [h0])
private lemma all_dec_iff {D : Set ℤ} {n : ℕ} {u : ℕ → ℤ} {N : ℕ} {z : Fin (n + 1) → ℤ} : (∀ i : Fin
  (n + 1), decorrelatedWalk D u N i.1 = sSt (z i)) ↔ (∀ i : Fin (n + 1), u i.1 = z i) ∧ fTC D z < N
  := (by simp_rw [decorrelatedWalk_eq_siteState_iff, forall_and]; refine ⟨fun ⟨hlt, hu⟩ ↦ ⟨hu,
           tC_eq_f hu ▸ hlt (Fin.last n)⟩, fun ⟨hu, hlt⟩ ↦ ⟨fun i ↦ (trapVisitCountBefore_mono_time
           D u (Nat.le_of_lt_succ i.2)).trans_lt (tC_eq_f hu ▸ hlt), hu⟩⟩)
private lemma dec_sites (D : Set ℤ) (x₀ : ℤ) (n : ℕ) (z : Fin (n + 1) → ℤ) : ((cLaw x₀).map (dPref D
  (n + 1))) {fun i ↦ sSt (z i)} = ((tLaw D x₀).map (fPref WSt (n + 1))) {fun i ↦ sSt (z i)} := (by
  rw [Measure.map_apply (mDecP D (n + 1)) (mSing _)]; have hpre : dPref D (n + 1) ⁻¹'
    {fun i ↦ sSt (z i)} = (fPref ℤ (n + 1) ⁻¹' {z}) ×ˢ {N : ℕ | fTC D z < N} := (by
    ext ⟨u, N⟩; simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_prod, mem_ofPred_eq,
      dPref, fPref, all_dec_iff]); rw [hpre, Measure.prod_prod, ← Measure.map_apply (by fun_prop)
    (mSing z), srwLaw, mc_pref, mc_pref, geomOneThirdMeasure_Ioi, mul_assoc, ← prod_t_site,
    dirac_i_s])
private lemma dec_snoc (D : Set ℤ) (x₀ : ℤ) (n : ℕ) (z : Fin (n + 1) → ℤ) : ((cLaw x₀).map (dPref D
  (n + 2))) {snocSink z} = ((tLaw D x₀).map (fPref WSt (n + 2))) {snocSink z} := (by
  let w : Fin (n + 2) → WSt := snocSink z; change ((cLaw x₀).map (dPref D (n + 2))) {w} = ((tLaw D
    x₀).map (fPref WSt (n + 2))) {w}; rw [Measure.map_apply (mDecP D (n + 2)) (mSing _)]; let S :
    Set ℕ := if z (Fin.last n) ∈ D then {fTC D z + 1} else ∅; have hpre : dPref D (n + 2) ⁻¹' {w} =
    (fPref ℤ (n + 1) ⁻¹' {z}) ×ˢ S := (by
    ext ⟨u, N⟩; simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_prod, dPref, fPref]; rw
      [Fin.forall_fin_succ' (n := n + 1)]; dsimp only [w, snocSink]; simp only [Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last, all_dec_iff, decorrelatedWalk_eq_sinkState_iff,
      and_assoc]; refine and_congr_right fun hu ↦ ?_; have hun : u n = z (Fin.last n) := hu
      (Fin.last n); have hsucc := trapVisitCountBefore_succ D u n; rw [tC_eq_f hu, hun] at hsucc;
      dsimp only [S]; by_cases hzD : z (Fin.last n) ∈ D; exacts [ (by
      rw [iteL hzD] at hsucc ⊢; rw [hsucc, mem_singleton_iff]; omega), (by
      rw [iteR hzD] at hsucc ⊢; rw [hsucc, mem_empty_iff_false, iff_false]; omega)]); have hS_meas :
    geomOneThirdMeasure S = p23 ^ (fTC D z) * tK D (sSt (z (Fin.last n))) {kSt} := (by
    dsimp only [S]; rw [trappedWalkKernel_site_sink_singleton]; by_cases hzD : z (Fin.last n) ∈ D;
      exacts [ (by rw [iteL hzD, iteL hzD, geomOneThirdMeasure_singleton_succ]), (by
      rw [iteR hzD, iteR hzD, measure_empty, mul_zero])]); rw [hpre, Measure.prod_prod, ←
    Measure.map_apply (by fun_prop) (mSing z), srwLaw, mc_pref, mc_pref, hS_meas,
    Fin.prod_univ_castSucc]; have h0_eq : w 0 = sSt (z 0) := (by
    change w (Fin.castSucc 0) = _; simp [w]); have hprod_init : (∏ i : Fin n, tK D (w
    i.castSucc.castSucc) {w i.castSucc.succ}) = (∏ i : Fin n, srwKernel (z i.castSucc) {z i.succ}) *
    p23 ^ (fTC D z) := (by
    rw [← prod_t_site]; exact Finset.prod_congr rfl fun i _ ↦ (by
      dsimp only [w, snocSink]; rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]));
    have hlast_factor : tK D (w (Fin.last n).castSucc) {w (Fin.last n).succ} = tK D (sSt (z
    (Fin.last n))) {kSt} := (by
    dsimp only [w, snocSink]; rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]); rw [h0_eq,
    hprod_init, hlast_factor, dirac_i_s]; ring)
/-- **Proposition 4.1 (finite-prefix cylinder laws, Section 4, lines 530–547)**. -/
theorem decorrelatedWalk_prefix_apply_singleton (D : Set ℤ) (x₀ : ℤ) (n : ℕ) (w : Fin (n + 1) → WSt)
  : (((srwLaw x₀).prod geomOneThirdMeasure).map (fun p : (ℕ → ℤ) × ℕ ↦ fun i : Fin (n + 1) ↦
  decorrelatedWalk D p.1 p.2 i.1)) {w} = ((mcLaw (mDirac (sSt x₀)) (tK D)).map (fun ω : ℕ → WSt ↦
  fun i : Fin (n + 1) ↦ ω i.1)) {w} := by
  change ((cLaw x₀).map (dPref D (n + 1))) {w} = ((tLaw D x₀).map (fPref WSt (n + 1))) {w}; refine
    Nat.rec (fun w ↦ ?_) (fun n ih w ↦ ?_) n w
  · rcases hw0 : w 0 with z₀ | _; exacts [ (by
      have hw : w = fun _ : Fin 1 ↦ sSt z₀ := (by ext i; rw [Fin.fin_one_eq_zero i, hw0]); exact hw
        ▸ dec_sites D x₀ 0 (fun _ ↦ z₀)), (by
      rw [Measure.map_apply (mDecP D 1) (mSing _), mc_pref, hw0, dirac_ws, iteR (fun h :
        WalkState.sink = sSt x₀ ↦ by nomatch h), zero_mul]; have hpre : dPref D 1 ⁻¹' {w} = (univ :
        Set (ℕ → ℤ)) ×ˢ ({0} : Set ℕ) := (by
        ext ⟨u, N⟩; simp only [mem_preimage, mem_singleton_iff, funext_iff, Fin.forall_fin_one,
          Fin.val_zero, hw0, mem_prod, mem_univ, true_and, dPref]; change decorrelatedWalk D u N 0 =
          kSt ↔ N = 0; rw [decorrelatedWalk_eq_sinkState_iff, trapVisitCountBefore_zero,
          Nat.le_zero]); rw [hpre, Measure.prod_prod, geomOneThirdMeasure_singleton_zero,
        mul_zero])]
  · by_cases hleave : ∃ j : Fin (n + 1), w j.castSucc = kSt ∧ w j.succ ≠ kSt
    · rcases hleave with ⟨j, hj1, hj2⟩; rw [Measure.map_apply (mDecP D (n + 2)) (mSing _), mc_pref];
        have hempty : dPref D (n + 2) ⁻¹' {w} = ∅ := (by
        ext ⟨u, N⟩; simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_empty_iff_false,
          iff_false, not_forall, dPref]; by_cases h : decorrelatedWalk D u N j.castSucc.1 = w
          j.castSucc; exacts [ (by
          refine ⟨j.succ, ?_⟩; rw [hj1, decorrelatedWalk_eq_sinkState_iff] at h; have hsucc :
            decorrelatedWalk D u N j.succ.1 = kSt := decorrelatedWalk_eq_sinkState_iff.mpr (h.trans
            (trapVisitCountBefore_mono_time D u (Nat.le_succ j.1))); exact hsucc ▸ hj2.symm), (by
          exact ⟨j.castSucc, h⟩)]); have hprod0 : (∏ i : Fin (n + 1), tK D (w i.castSucc)
        {w i.succ}) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj1, hj2]); rw [hempty,
        measure_empty, hprod0, mul_zero]
    · have hstay (a b : ℕ) (ha : a ≤ b) : ∀ (hb : b < n + 2), w ⟨a, lt_of_le_of_lt ha hb⟩ = kSt → w
        ⟨b, hb⟩ = kSt := Nat.le_induction (fun _ h ↦ h) (fun b _ ihb hb1 ha_s ↦ by
          have hb : b < n + 1 := Nat.lt_of_succ_lt_succ hb1; by_contra hne; exact hleave ⟨⟨b, hb⟩,
            ihb (Nat.lt_succ_of_lt hb) ha_s, hne⟩) b ha
      have hsite {m : ℕ} (v : Fin m → WSt) (hv : ∀ i, v i ≠ kSt) : ∃ z : Fin m → ℤ, v = fun i ↦ sSt
        (z i) := ⟨fun i ↦ match v i with | .site x => x | .sink => 0, funext fun i ↦ by
          cases hvi : v i with | site x => simp [hvi] | sink => exact absurd hvi (hv i)⟩
      have hsnoc : w = Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) := (Fin.snoc_init_self w).symm;
        rcases hlast : w (Fin.last (n + 1)) with y | _
      · obtain ⟨z, rfl⟩ := hsite w fun i hi ↦ by
          have := hstay i.1 (n + 1) (Nat.le_of_lt_succ i.2) (Nat.lt_succ_self _) hi; change w
            (Fin.last (n + 1)) = kSt at this; rw [hlast] at this; nomatch this
        exact dec_sites D x₀ (n + 1) z
      · rcases hprev : w (Fin.castSucc (Fin.last n)) with x | _
        · obtain ⟨z, hinit⟩ := hsite (Fin.init w) fun i hi ↦ by
            have := hstay i.1 n (Nat.le_of_lt_succ i.2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) hi;
              change w (Fin.castSucc (Fin.last n)) = kSt at this; rw [hprev] at this; nomatch this
          rw [hsnoc, hinit, hlast]; exact dec_snoc D x₀ n z
        · have hpre_eq : dPref D (n + 2) ⁻¹' {w} = dPref D (n + 1) ⁻¹' {Fin.init w} := by
            ext ⟨u, N⟩; simp only [mem_preimage, mem_singleton_iff, funext_iff, dPref]; refine ⟨fun
              h i ↦ h i.castSucc, fun h i ↦ Fin.lastCases ?_ (fun j ↦ h j) i⟩; rw [hlast,
              Fin.val_last]; have hn : decorrelatedWalk D u N n = kSt := (by
              simpa [Fin.init, hprev] using h (Fin.last n)); rw [decorrelatedWalk_eq_sinkState_iff]
              at hn ⊢; exact hn.trans (trapVisitCountBefore_mono_time D u (Nat.le_succ n))
          have hR : ((tLaw D x₀).map (fPref WSt (n + 2))) {w} = ((tLaw D x₀).map (fPref WSt (n +
            1))) {Fin.init w} := (by
            rw [mc_pref, mc_pref, Fin.prod_univ_castSucc]; have h0 : w 0 = (Fin.init w) 0 := rfl;
              have hlast_step : tK D (w (Fin.last n).castSucc) {w (Fin.last n).succ} = 1 := (by
              rw [Fin.succ_last, hprev, hlast]; simp); rw [h0, hlast_step, mul_one]; rfl); rw
            [Measure.map_apply (mDecP D (n + 2)) (mSing _), hpre_eq, ← Measure.map_apply (mDecP D (n
            + 1)) (mSing _), hR, ih (Fin.init w)]
/-- **Proposition 4.1 (`\label{prop:Decorrelation walk}`, Section 4, line 530)**: the decorrelated
process $V_n = \mathrm{decorrelatedWalk}\ D\ U\ \mathcal{N}\ n$ has the same path-space law as the
trapped random walk started at $x_0$. -/
theorem map_decorrelatedWalk_eq_markovChainLaw (D : Set ℤ) (x₀ : ℤ) : ((srwLaw x₀).prod
  geomOneThirdMeasure).map (fun p : (ℕ → ℤ) × ℕ ↦ fun n ↦ decorrelatedWalk D p.1 p.2 n) = mcLaw
  (mDirac (sSt x₀)) (tK D) := (by
  have hm : Measurable (fun p : (ℕ → ℤ) × ℕ ↦ fun n ↦ decorrelatedWalk D p.1 p.2 n) :=
    measurable_pi_iff.mpr fun n ↦ mDec D n; symm; refine measure_eq_of_prefixProj_map_eq fun m ↦ ?_;
    rcases m with _ | n; exacts [ (by
    refine Measure.ext_of_singleton fun w ↦ ?_; have hw : ({w} : Set (Fin 0 → WSt)) = univ := (by
      ext v; simp [Subsingleton.elim v w]); have hprob : IsProbabilityMeasure ((((srwLaw x₀).prod
      geomOneThirdMeasure).map (fun p : (ℕ → ℤ) × ℕ ↦ fun n ↦ decorrelatedWalk D p.1 p.2 n)).map
      (prefixProj WSt 0)) := Measure.isProbabilityMeasure_map_iff (measurable_prefixProj
      0).aemeasurable |>.mpr (Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.mpr
      inferInstance); rw [hw, measure_univ, measure_univ]), (by
    refine Measure.ext_of_singleton fun w ↦ ?_; have hcomp : prefixProj WSt (n + 1) ∘ (fun p : (ℕ →
      ℤ) × ℕ ↦ fun k ↦ decorrelatedWalk D p.1 p.2 k) = dPref D (n + 1) := rfl; rw [Measure.map_map
      (measurable_prefixProj (n + 1)) hm, hcomp]; exact (decorrelatedWalk_prefix_apply_singleton D
      x₀ n w).symm)])
end Papers.arxiv_2509_03697
