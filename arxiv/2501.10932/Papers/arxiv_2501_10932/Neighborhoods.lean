module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2501_10932.Defs
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.IrreducibleReduction
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import Mathlib.MeasureTheory.Measure.Support


/-!
# Laplace Asymptotics and Neighborhood Subshifts of Finite Type (`arXiv:2501.10932`)

Formalizes the finite-sum Laplace asymptotics (`lem-laplace`, Section 2.3), the $\varepsilon$-tube
neighborhoods $B(C, \varepsilon)$ and maximal invariant subshifts $\Sigma_{i, \varepsilon}$
(Section 3.1), the weak* accumulation support lemma (`lem-accunueps`), the uniform preimage escape
lemma (`lem-antecompo2`), and the restricted transfer operator $\mathcal{L}_{i, \varepsilon}$.

## Source correspondence
- `main.tex`:
  - Section 2.3 (lines 675–711): Lemma `lem-laplace` (`tendsto_one_div_mul_log_sum_exp`,
    `tendsto_inv_mul_log_sum_exp_atTop`).
  - Section 3.1 (lines 815–861, 910–912, 947): neighborhoods `sftNbhd`, maximal invariant SFTs
    `maxInvNbhd`, Lemma `lem-accunueps` (`support_weakLimit_conformal`), Lemma `lem-antecompo2`
    (`exists_escape_time_of_ssubset`), and `nbhdTransferOp`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section LaplaceMethod

/-- Finite-sum Laplace principle along a sequence $\beta_n \to +\infty$ with convergent
perturbations $v_{n, i} \to v_i$:
$\lim_{n \to \infty} \frac{1}{\beta_n} \log \sum_{i} \exp(\beta_n (c_i + v_{n, i})) =
\max_i (c_i + v_i)$. -/
theorem tendsto_inv_mul_log_sum_exp_atTop {k : ℕ} (hk : 1 ≤ k)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (c : Fin k → ℝ) {v_seq : ℕ → Fin k → ℝ} {v : Fin k → ℝ}
    (hv : ∀ i : Fin k, Tendsto (fun n ↦ v_seq n i) atTop (𝓝 (v i))) :
    Tendsto (fun n : ℕ ↦
      (β n)⁻¹ * Real.log (∑ i : Fin k, Real.exp (β n * (c i + v_seq n i))))
      atTop (𝓝 (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ c i + v i)) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let L : ℝ := Finset.univ.sup' hne fun i ↦ c i + v i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ c i + v i)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hβ.eventually (eventually_gt_atTop 0)).and
    ((((tendsto_const_nhds (x := Real.log (k : ℝ))).div_atTop hβ).eventually
      (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))).and
      (eventually_all.mpr fun i ↦ eventually_atTop.mpr <| by
        simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hv i) (ε / 2) (by positivity))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hβn, hlogkn, hvn⟩ := hN n hn
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (β n * (c i + v_seq n i)) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hne
  have hlow : L - ε / 2 ≤
      (β n)⁻¹ * Real.log (∑ i : Fin k, Real.exp (β n * (c i + v_seq n i))) := by
    have hv0 := (abs_lt.mp (hvn i₀)).1
    have hL_eq : L = c i₀ + v i₀ := hi₀
    have hcv : L - ε / 2 ≤ c i₀ + v_seq n i₀ := by linarith
    have hlog := Real.log_le_log (Real.exp_pos _)
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcv hβn.le)).trans
        (Finset.single_le_sum (f := fun i ↦ Real.exp (β n * (c i + v_seq n i)))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)))
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβn.le)
    rwa [inv_mul_cancel_left₀ hβn.ne'] at hmul
  have hhigh : (β n)⁻¹ * Real.log (∑ i : Fin k, Real.exp (β n * (c i + v_seq n i))) < L + ε := by
    have hterm : ∑ i : Fin k, Real.exp (β n * (c i + v_seq n i)) ≤
        (k : ℝ) * Real.exp (β n * (L + ε / 2)) := by
      calc ∑ i : Fin k, Real.exp (β n * (c i + v_seq n i))
          ≤ ∑ _ : Fin k, Real.exp (β n * (L + ε / 2)) :=
            Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
              have hvi := (abs_lt.mp (hvn i)).2
              have hleL : c i + v i ≤ L := Finset.le_sup' (fun j ↦ c j + v j) (Finset.mem_univ i)
              linarith) hβn.le)
        _ = (k : ℝ) * Real.exp (β n * (L + ε / 2)) := by simp [nsmul_eq_mul]
    have hlog := Real.log_le_log hsum_pos hterm
    rw [Real.log_mul (Nat.cast_pos.mpr hk).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβn.le)
    rw [mul_add, inv_mul_cancel_left₀ hβn.ne', div_eq_inv_mul] at hmul
    rw [div_eq_inv_mul] at hlogkn; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Lemma `lem-laplace` (Section 2.3): for continuous
$\varphi_1, \dots, \varphi_k : E \to \mathbb{R}$, continuous $\phi_{n, i} \to \phi_i$ uniformly on
$E$, and $x_n \to x$,
$\lim_{n \to \infty} \frac{1}{n} \log \sum_{i=1}^k \exp(n \varphi_i(x_n) + n \phi_{n, i}(x_n)) =
\max_i (\varphi_i(x) + \phi_i(x))$. -/
theorem tendsto_one_div_mul_log_sum_exp {E : Type*} [TopologicalSpace E]
    {k : ℕ} (hk : 1 ≤ k) {φ : Fin k → E → ℝ} (hφ : ∀ i, Continuous (φ i))
    {ϕ_seq : ℕ → Fin k → E → ℝ} (hϕ_seq : ∀ n i, Continuous (ϕ_seq n i))
    {ϕ : Fin k → E → ℝ} (hunif : ∀ i, TendstoUniformly (fun n ↦ ϕ_seq n i) (ϕ i) atTop)
    {x_seq : ℕ → E} {x : E} (hx : Tendsto x_seq atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * Real.log (∑ i : Fin k,
        Real.exp ((n : ℝ) * φ i (x_seq n) + (n : ℝ) * ϕ_seq n i (x_seq n))))
      atTop (𝓝 (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ φ i x + ϕ i x)) := by
  let v_seq : ℕ → Fin k → ℝ := fun n i ↦ (φ i (x_seq n) - φ i x) + ϕ_seq n i (x_seq n)
  have hv : ∀ i : Fin k, Tendsto (fun n ↦ v_seq n i) atTop (𝓝 (ϕ i x)) := fun i ↦ by
    have h1 : Tendsto (fun n ↦ φ i (x_seq n) - φ i x) atTop (𝓝 0) := by
      simpa using ((hφ i).continuousAt.tendsto.comp hx).sub (tendsto_const_nhds (x := φ i x))
    have hϕ_cont : Continuous (ϕ i) := (hunif i).continuous (.of_forall fun n ↦ hϕ_seq n i)
    have h2 : Tendsto (fun n ↦ ϕ_seq n i (x_seq n)) atTop (𝓝 (ϕ i x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp (hunif i) (ε / 2) (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        (hϕ_cont.continuousAt.tendsto.comp hx) (ε / 2) (by positivity)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hd1 : |ϕ_seq n i (x_seq n) - ϕ i (x_seq n)| < ε / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hN₁ n (le_of_max_le_left hn) (x_seq n)
      have hd2 : |ϕ i (x_seq n) - ϕ i x| < ε / 2 := hN₂ n (le_of_max_le_right hn)
      rw [Real.dist_eq]; exact (abs_sub_le _ (ϕ i (x_seq n)) _).trans_lt (by linarith)
    simpa [v_seq] using h1.add h2
  refine (tendsto_inv_mul_log_sum_exp_atTop hk tendsto_natCast_atTop_atTop (fun i ↦ φ i x)
    hv).congr fun n ↦ ?_
  simp only [one_div, v_seq]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring)

end LaplaceMethod

section NeighborhoodSft

variable {ι : Type*} {T : ι → ι → Prop}

/-- Open $\varepsilon$-tube neighborhood
$B(C, \varepsilon) = \{x \mid \exists y \in C,\ d(x, y) < \varepsilon\}$
in `Dynamics.OneSidedMarkovSpace T`. -/
@[expose] def sftNbhd (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    Set (Dynamics.OneSidedMarkovSpace T) :=
  {x | ∃ y ∈ C, sftDist x y < ε}

lemma sftNbhd_def (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    sftNbhd C ε = {x | ∃ y ∈ C, sftDist x y < ε} := rfl

@[simp] lemma mem_sftNbhd_iff {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ}
    {x : Dynamics.OneSidedMarkovSpace T} :
    x ∈ sftNbhd C ε ↔ ∃ y ∈ C, sftDist x y < ε := Iff.rfl

/-- Maximal forward-invariant subset
$\Sigma_{i, \varepsilon} = \bigcap_{k \ge 0} \sigma^{-k}(B(C, \varepsilon))$
contained in `sftNbhd C ε`. -/
@[expose] def maxInvNbhd (T : ι → ι → Prop) (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    Set (Dynamics.OneSidedMarkovSpace T) :=
  {x | ∀ k : ℕ, (Dynamics.oneSidedMarkovShift T)^[k] x ∈ sftNbhd C ε}

lemma maxInvNbhd_def (T : ι → ι → Prop) (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    maxInvNbhd T C ε = {x | ∀ k : ℕ, (Dynamics.oneSidedMarkovShift T)^[k] x ∈ sftNbhd C ε} := rfl

@[simp] lemma mem_maxInvNbhd_iff {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)}
    {ε : ℝ} {x : Dynamics.OneSidedMarkovSpace T} :
    x ∈ maxInvNbhd T C ε ↔ ∀ k : ℕ, (Dynamics.oneSidedMarkovShift T)^[k] x ∈ sftNbhd C ε := Iff.rfl

lemma subset_sftNbhd {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ} (hε : 0 < ε) :
    C ⊆ sftNbhd C ε := fun x hx ↦ ⟨x, hx, by simpa using hε⟩

lemma sftNbhd_mono {C₁ C₂ : Set (Dynamics.OneSidedMarkovSpace T)} {ε₁ ε₂ : ℝ}
    (hC : C₁ ⊆ C₂) (hε : ε₁ ≤ ε₂) : sftNbhd C₁ ε₁ ⊆ sftNbhd C₂ ε₂ :=
  fun _ ⟨y, hy, hd⟩ ↦ ⟨y, hC hy, lt_of_lt_of_le hd hε⟩

lemma maxInvNbhd_subset_sftNbhd (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    maxInvNbhd T C ε ⊆ sftNbhd C ε := fun _ hx ↦ hx 0

lemma subset_maxInvNbhd {C : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC : MapsTo (Dynamics.oneSidedMarkovShift T) C C) {ε : ℝ} (hε : 0 < ε) :
    C ⊆ maxInvNbhd T C ε := fun _ hx k ↦ subset_sftNbhd hε (hC.iterate k hx)

lemma maxInvNbhd_mapsTo (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ) :
    MapsTo (Dynamics.oneSidedMarkovShift T) (maxInvNbhd T C ε) (maxInvNbhd T C ε) :=
  fun x hx k ↦ by rw [← Function.iterate_succ_apply]; exact hx (k + 1)

lemma maxInvNbhd_mono {C₁ C₂ : Set (Dynamics.OneSidedMarkovSpace T)} {ε₁ ε₂ : ℝ}
    (hC : C₁ ⊆ C₂) (hε : ε₁ ≤ ε₂) : maxInvNbhd T C₁ ε₁ ⊆ maxInvNbhd T C₂ ε₂ :=
  fun _ hx k ↦ sftNbhd_mono hC hε (hx k)

lemma isClopen_sftBall_pow [TopologicalSpace ι] [DiscreteTopology ι]
    (x : Dynamics.OneSidedMarkovSpace T) (n : ℕ) :
    IsClopen {y : Dynamics.OneSidedMarkovSpace T | sftDist x y < (2 : ℝ) ^ (-(n : ℤ))} := by
  have heq : {y : Dynamics.OneSidedMarkovSpace T | sftDist x y < (2 : ℝ) ^ (-(n : ℤ))} =
      Subtype.val ⁻¹' (⋂ k : Fin (n + 1), (fun w : ℕ → ι ↦ w k.1) ⁻¹' {x.1 k.1}) := by
    ext y; simp only [Set.mem_ofPred_eq, sftDist_lt_pow_iff, Dynamics.oneSidedAgreesUpTo_iff,
      Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun h k ↦ (h k.1 k.2).symm, fun h k hk ↦ (h ⟨k, hk⟩).symm⟩
  rw [heq]
  exact ⟨(isClosed_iInter fun k : Fin (n + 1) ↦
      (isClosed_discrete {x.1 k.1}).preimage (continuous_apply k.1)).preimage
      continuous_subtype_val,
    (isOpen_iInter_of_finite fun k : Fin (n + 1) ↦
      (isOpen_discrete {x.1 k.1}).preimage (continuous_apply k.1)).preimage
      continuous_subtype_val⟩

lemma exists_sftBall_pow_subset_of_isOpen [TopologicalSpace ι]
    {U : Set (Dynamics.OneSidedMarkovSpace T)} (hU : IsOpen U)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ U) :
    ∃ n : ℕ, {y : Dynamics.OneSidedMarkovSpace T | sftDist x y < (2 : ℝ) ^ (-(n : ℤ))} ⊆ U := by
  rw [isOpen_induced_iff] at hU; obtain ⟨V, hV, rfl⟩ := hU
  rw [isOpen_pi_iff] at hV; obtain ⟨I, u, hu, hsub⟩ := hV x.1 hx
  refine ⟨I.sup id, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  rw [← sftDist_lt_pow_iff.mp hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact (hu i hi).2

/-- Every open $\varepsilon$-tube `sftNbhd C ε` ($\varepsilon > 0$) in `OneSidedMarkovSpace T` is
clopen in the product topology. -/
theorem isClopen_sftNbhd [TopologicalSpace ι] [DiscreteTopology ι]
    (C : Set (Dynamics.OneSidedMarkovSpace T)) {ε : ℝ} (hε : 0 < ε) :
    IsClopen (sftNbhd C ε) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
    simpa [one_div, inv_pow, zpow_neg, zpow_natCast] using hn
  have hball_inv : ∀ x x' : Dynamics.OneSidedMarkovSpace T,
      sftDist x x' < (2 : ℝ) ^ (-(n : ℤ)) → x ∈ sftNbhd C ε → x' ∈ sftNbhd C ε := by
    rintro x x' hxx' ⟨y, hyC, hxy⟩
    refine ⟨y, hyC, (sftDist_ultrametric x' x y).trans_lt ?_⟩
    rw [sftDist_symm x' x]; exact max_lt (hxx'.trans hn') hxy
  have hopen_of : ∀ S : Set (Dynamics.OneSidedMarkovSpace T),
      (∀ x ∈ S, {x' | sftDist x x' < (2 : ℝ) ^ (-(n : ℤ))} ⊆ S) → IsOpen S := fun S hS ↦
    isOpen_iff_mem_nhds.mpr fun x hx ↦ Filter.mem_of_superset
      ((isClopen_sftBall_pow x n).2.mem_nhds (by simp [sftDist_self])) (hS x hx)
  refine ⟨?_, hopen_of _ fun x hx x' hx' ↦ hball_inv x x' hx' hx⟩
  rw [← isOpen_compl_iff]
  refine hopen_of _ fun x hx x' hx' hx'S ↦ hx ?_
  change sftDist x x' < (2 : ℝ) ^ (-(n : ℤ)) at hx'
  rw [sftDist_symm] at hx'; exact hball_inv x' x hx' hx'S

/-- For every $\varepsilon > 0$, `maxInvNbhd T C ε` is closed in `OneSidedMarkovSpace T`. -/
theorem isClosed_maxInvNbhd [TopologicalSpace ι] [DiscreteTopology ι]
    (C : Set (Dynamics.OneSidedMarkovSpace T)) {ε : ℝ} (hε : 0 < ε) :
    IsClosed (maxInvNbhd T C ε) := by
  have heq : maxInvNbhd T C ε =
      ⋂ k : ℕ, ((Dynamics.oneSidedMarkovShift T)^[k]) ⁻¹' sftNbhd C ε := by ext x; simp [maxInvNbhd]
  rw [heq]
  exact isClosed_iInter fun k ↦
    (isClopen_sftNbhd C hε).1.preimage ((Dynamics.continuous_oneSidedMarkovShift T).iterate k)

/-- Decreasing intersection $\bigcap_{m \ge 0} \Sigma_{C, 1/(m+1)} = C$ for closed
$\sigma$-invariant $C$. -/
theorem iInter_maxInvNbhd_eq [TopologicalSpace ι]
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC_closed : IsClosed C)
    (hC_inv : MapsTo (Dynamics.oneSidedMarkovShift T) C C) :
    (⋂ m : ℕ, maxInvNbhd T C (1 / (m + 1 : ℝ))) = C := by
  refine subset_antisymm ?_ (subset_iInter fun m ↦ subset_maxInvNbhd hC_inv (by positivity))
  intro x hx; rw [mem_iInter] at hx
  choose y hyC hyd using fun m : ℕ ↦ hx m 0
  have htendsto : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro k
    refine tendsto_nhds_of_eventually_eq ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ (k : ℤ))
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hm_gt : (2 : ℝ) ^ (k : ℤ) < m + 1 :=
      hM.trans_le (by exact_mod_cast Nat.le_add_right_of_le hm)
    have h1m : 1 / (m + 1 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity)]; exact hm_gt
    exact (sftDist_lt_pow_iff.mp ((hyd m).trans h1m) k (Nat.lt_succ_self k)).symm
  exact hC_closed.mem_of_tendsto htendsto (.of_forall hyC)

/-- Any proper closed set $C \ne \mathrm{univ}$ has a positive $\varepsilon_0$ with
`sftNbhd C ε₀ ≠ Set.univ`. -/
theorem exists_sftNbhd_ne_univ [TopologicalSpace ι]
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC_closed : IsClosed C) (hne : C ≠ Set.univ) :
    ∃ ε₀ > 0, sftNbhd C ε₀ ≠ Set.univ := by
  have hex : ∃ x, x ∉ C := by by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨n, hball⟩ := exists_sftBall_pow_subset_of_isOpen hC_closed.isOpen_compl hx
  refine ⟨(2 : ℝ) ^ (-(n : ℤ)), by positivity, fun huniv ↦ ?_⟩
  obtain ⟨y, hyC, hxy⟩ : x ∈ sftNbhd C ((2 : ℝ) ^ (-(n : ℤ))) := by rw [huniv]; trivial
  exact hball hxy hyC

lemma one_le_subshiftWordCount [Finite ι]
    {K : Set (Dynamics.OneSidedMarkovSpace T)} (hK : K.Nonempty) (n : ℕ) :
    1 ≤ subshiftWordCount T K n := by
  classical
  obtain ⟨x, hx⟩ := hK; rw [subshiftWordCount_def]
  have : Nonempty {w : Fin n → ι // IsSubshiftWord T K n w} :=
    ⟨⟨fun j ↦ x.1 j.1, x, hx, fun _ ↦ rfl⟩⟩
  exact Nat.card_pos

lemma bddBelow_subshiftWordCount [Finite ι]
    {K : Set (Dynamics.OneSidedMarkovSpace T)} (hK : K.Nonempty) :
    BddBelow ((fun n : ℕ ↦ Real.log (subshiftWordCount T K n) / (n : ℝ)) '' Set.Ici 1) :=
  ⟨0, (by
    rintro _ ⟨n, _, rfl⟩
    have h1 : (1 : ℝ) ≤ (subshiftWordCount T K n : ℝ) := by
      exact_mod_cast one_le_subshiftWordCount hK n
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n))⟩

/-- Monotonicity of `subshiftEntropy` under inclusion of nonempty subsets. -/
theorem subshiftEntropy_le_subshiftEntropy_of_subset [Finite ι]
    {K₁ K₂ : Set (Dynamics.OneSidedMarkovSpace T)} (hsub : K₁ ⊆ K₂) (hne : K₁.Nonempty) :
    subshiftEntropy T K₁ ≤ subshiftEntropy T K₂ := by
  classical
  rw [subshiftEntropy_def, subshiftEntropy_def]
  have hle_cnt (n : ℕ) : subshiftWordCount T K₁ n ≤ subshiftWordCount T K₂ n := by
    rw [subshiftWordCount_def, subshiftWordCount_def]
    exact Nat.card_le_card_of_injective
      (fun w : {w : Fin n → ι // IsSubshiftWord T K₁ n w} ↦
        (⟨w.1, let ⟨x, hx, hw⟩ := w.2; ⟨x, hsub hx, hw⟩⟩ :
          {w : Fin n → ι // IsSubshiftWord T K₂ n w}))
      (fun w₁ w₂ h ↦ by cases w₁; cases w₂; cases h; rfl)
  refine le_csInf ((Set.nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  exact (csInf_le (bddBelow_subshiftWordCount hne) ⟨n, hn, rfl⟩).trans
    (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (one_le_subshiftWordCount hne n))
        (Nat.cast_le.mpr (hle_cnt n)))
      (Nat.cast_nonneg n))

/-- Upper semicontinuity / convergence of topological entropies
$\lim_{m \to \infty} h_{\mathrm{top}}(\Sigma_{C, 1/(m+1)}) = h_{\mathrm{top}}(C)$ (line 947). -/
theorem tendsto_subshiftEntropy_maxInvNbhd [Finite ι]
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hne : C.Nonempty)
    (hC_inv : MapsTo (Dynamics.oneSidedMarkovShift T) C C) :
    Tendsto (fun m : ℕ ↦ subshiftEntropy T (maxInvNbhd T C (1 / (m + 1 : ℝ))))
      atTop (𝓝 (subshiftEntropy T C)) := by
  classical
  let hSeq (m : ℕ) : ℝ := subshiftEntropy T (maxInvNbhd T C (1 / (m + 1 : ℝ)))
  have hge (m : ℕ) : subshiftEntropy T C ≤ hSeq m :=
    subshiftEntropy_le_subshiftEntropy_of_subset (subset_maxInvNbhd hC_inv (by positivity)) hne
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlt_inf : sInf ((fun n : ℕ ↦ Real.log (subshiftWordCount T C n) / (n : ℝ)) '' Set.Ici 1) <
      subshiftEntropy T C + ε := by rw [← subshiftEntropy_def]; exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨n, hn1, rfl⟩, hn_lt⟩ :=
    exists_lt_of_csInf_lt ((Set.nonempty_Ici (a := (1 : ℕ))).image _) hlt_inf
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ ((n - 1 : ℕ) : ℤ))
  refine ⟨M, fun m hm ↦ ?_⟩
  have hword_eq : subshiftWordCount T (maxInvNbhd T C (1 / (m + 1 : ℝ))) n ≤
      subshiftWordCount T C n := by
    rw [subshiftWordCount_def, subshiftWordCount_def]
    refine Nat.card_le_card_of_injective
      (fun w : {w : Fin n → ι // IsSubshiftWord T (maxInvNbhd T C (1 / (m + 1 : ℝ))) n w} ↦
        (⟨w.1, by
          obtain ⟨x, hx_max, hx_w⟩ := w.2; obtain ⟨y, hyC, hxy⟩ := hx_max 0
          dsimp only [Function.iterate_zero, id_eq] at hxy
          have h1 : 1 / (m + 1 : ℝ) ≤ (2 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
          have hagree := sftDist_lt_pow_iff.mp (hxy.trans_le h1)
          refine ⟨y, hyC, fun j ↦ ?_⟩
          rw [← hagree j.1 (by omega), hx_w j]⟩ :
          {w : Fin n → ι // IsSubshiftWord T C n w}))
      (fun w₁ w₂ h ↦ by cases w₁; cases w₂; cases h; rfl)
  have hKm_ne : (maxInvNbhd T C (1 / (m + 1 : ℝ))).Nonempty :=
    hne.mono (subset_maxInvNbhd hC_inv (by positivity))
  have hle_n : hSeq m ≤ Real.log (subshiftWordCount T C n) / (n : ℝ) :=
    (csInf_le (bddBelow_subshiftWordCount hKm_ne) ⟨n, hn1, rfl⟩).trans
      (div_le_div_of_nonneg_right
        (Real.log_le_log (Nat.cast_pos.mpr (one_le_subshiftWordCount hKm_ne n))
          (Nat.cast_le.mpr hword_eq))
        (Nat.cast_nonneg n))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge m))]; linarith

/-- Convergence of topological entropies
$\lim_{\varepsilon \to 0^+} h_{\mathrm{top}}(\Sigma_{C, \varepsilon}) = h_{\mathrm{top}}(C)$
(Section 3.2, line 947). -/
theorem tendsto_subshiftEntropy_maxInvNbhd_nhdsWithin [Finite ι]
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hne : C.Nonempty)
    (hC_inv : MapsTo (Dynamics.oneSidedMarkovShift T) C C) :
    Tendsto (fun ε : ℝ ↦ subshiftEntropy T (maxInvNbhd T C ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (subshiftEntropy T C)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM⟩ :=
    Metric.tendsto_atTop.mp (tendsto_subshiftEntropy_maxInvNbhd hne hC_inv) δ hδ
  have hM_dist := hM M le_rfl
  have hM_ge : subshiftEntropy T C ≤
      subshiftEntropy T (maxInvNbhd T C (1 / (M + 1 : ℝ))) :=
    subshiftEntropy_le_subshiftEntropy_of_subset (subset_maxInvNbhd hC_inv (by positivity)) hne
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hM_ge)] at hM_dist
  refine Filter.eventually_of_mem
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (M + 1 : ℝ))) fun ε hε ↦ ?_
  have hge : subshiftEntropy T C ≤ subshiftEntropy T (maxInvNbhd T C ε) :=
    subshiftEntropy_le_subshiftEntropy_of_subset (subset_maxInvNbhd hC_inv hε.1) hne
  have hle : subshiftEntropy T (maxInvNbhd T C ε) ≤
      subshiftEntropy T (maxInvNbhd T C (1 / (M + 1 : ℝ))) :=
    subshiftEntropy_le_subshiftEntropy_of_subset
      (maxInvNbhd_mono Subset.rfl hε.2.le)
      (hne.mono (subset_maxInvNbhd hC_inv hε.1))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

end NeighborhoodSft

section WeakLimitAndEscape

variable {ι : Type*}

private theorem support_mapClusterPt_conformal_filter [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsCompact C)
    {α : Type*} {F : Filter α} {ε : α → ℝ}
    (hε : Tendsto ε F (𝓝[>] (0 : ℝ)))
    {ν : α → ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    {ν_lim : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (hsupp : ∀ᶠ a in F,
      (ν a : Measure (Dynamics.OneSidedMarkovSpace T)) (maxInvNbhd T C (ε a)) = 1)
    (hclust : MapClusterPt ν_lim F ν) :
    (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) C = 1 ∧
      (∀ x ∉ C, ∃ ε₁ > 0,
        (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) {y | sftDist x y < ε₁} = 0) ∧
      (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C ∧
      interior (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C := by
  have houtside : ∀ x ∉ C, ∃ ε₁ > 0,
      (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) {y | sftDist x y < ε₁} = 0 := by
    intro x hx
    obtain ⟨n, hball⟩ := exists_sftBall_pow_subset_of_isOpen hC.isClosed.isOpen_compl hx
    let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ)); have hδ : 0 < δ := by positivity
    refine ⟨(2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)), by positivity, ?_⟩
    let B : Set (Dynamics.OneSidedMarkovSpace T) :=
      {y | sftDist x y < (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))}
    have hB_clopen : IsClopen B := isClopen_sftBall_pow x (n + 1)
    have hB_sub_δ : B ⊆ {y | sftDist x y < δ / 2} := fun z hz ↦ by
      have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = δ / 2 := by
        dsimp [δ]; rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
      exact hpow ▸ hz
    have hε_ev : ∀ᶠ a in F, ε a ∈ Set.Ioo 0 (δ / 2) :=
      hε.eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 2))
    have hzero_ev : ∀ᶠ a in F, (ν a : Measure (Dynamics.OneSidedMarkovSpace T)) B = 0 := by
      filter_upwards [hε_ev, hsupp] with a ha_ε ha_supp
      let K_a := maxInvNbhd T C (ε a)
      have hdisj : Disjoint B K_a := by
        rw [Set.disjoint_left]; intro z hzB hzK
        obtain ⟨y, hyC, hzy⟩ := hzK 0
        dsimp only [Function.iterate_zero, id_eq] at hzy
        have hxz : sftDist x z < δ / 2 := hB_sub_δ hzB
        have hzy' : sftDist z y < δ / 2 := hzy.trans ha_ε.2
        exact hball ((sftDist_triangle x z y).trans_lt (by linarith)) hyC
      have hcompl : (ν a : Measure (Dynamics.OneSidedMarkovSpace T)) K_aᶜ = 0 := by
        rw [prob_compl_eq_zero_iff (isClosed_maxInvNbhd C ha_ε.1).measurableSet]
        exact ha_supp
      exact measure_mono_null hdisj.subset_compl_right hcompl
    let fB : Dynamics.OneSidedMarkovSpace T →ᵇ ℝ := BoundedContinuousFunction.indicator B hB_clopen
    have hint_eq (μ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)) :
        ∫ z, fB z ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T)) =
          ((μ : Measure (Dynamics.OneSidedMarkovSpace T)) B).toReal := by
      simp only [fB, BoundedContinuousFunction.indicator_apply,
        integral_indicator_one hB_clopen.1.measurableSet]; rfl
    have hg_clust : MapClusterPt
        (∫ z, fB z ∂(ν_lim : Measure (Dynamics.OneSidedMarkovSpace T))) F
        (fun a ↦ ∫ z, fB z ∂(ν a : Measure (Dynamics.OneSidedMarkovSpace T))) :=
      hclust.continuousAt_comp
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fB).continuousAt
    have hlim_zero : ∫ z, fB z ∂(ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) = 0 := by
      by_contra hne
      have hfreq : ∃ᶠ a in F, ∫ z, fB z ∂(ν a : Measure (Dynamics.OneSidedMarkovSpace T)) ≠ 0 :=
        hg_clust.frequently (isOpen_compl_singleton.mem_nhds hne)
      exact hfreq (hzero_ev.mono fun a ha ↦ not_not.mpr (by rw [hint_eq, ha, ENNReal.toReal_zero]))
    rw [hint_eq, ENNReal.toReal_eq_zero_iff] at hlim_zero
    exact hlim_zero.resolve_right (measure_ne_top _ _)
  have hsupp_sub : (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C := by
    intro x hx; by_contra hxC
    obtain ⟨ε₁, hε₁, hzero⟩ := houtside x hxC
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε₁ (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : (2 : ℝ) ^ (-(k : ℤ)) < ε₁ := by
      simpa [one_div, inv_pow, zpow_neg, zpow_natCast] using hk
    have hnhds : {y | sftDist x y < (2 : ℝ) ^ (-(k : ℤ))} ∈ 𝓝 x :=
      (isClopen_sftBall_pow x k).2.mem_nhds (by simp [sftDist_self])
    have hnull : (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T))
        {y | sftDist x y < (2 : ℝ) ^ (-(k : ℤ))} = 0 :=
      measure_mono_null (fun _ hz ↦ lt_trans hz hk') hzero
    exact MeasureTheory.Measure.notMem_support_iff.mpr
      (Filter.eventually_smallSets.mpr ⟨_, hnhds, fun _ hsub ↦ measure_mono_null hsub hnull⟩) hx
  have hC_one : (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) C = 1 := by
    have hadd := measure_add_measure_compl hC.isClosed.measurableSet
      (μ := (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)))
    rw [measure_mono_null (compl_subset_compl.mpr hsupp_sub)
      MeasureTheory.Measure.measure_compl_support, add_zero, measure_univ] at hadd
    exact hadd
  exact ⟨hC_one, houtside, hsupp_sub, interior_subset.trans hsupp_sub⟩

/-- Lemma `lem-accunueps` (Section 3.1, lines 827–837, continuous-parameter form): any weak*
cluster point $\nu_{1/\infty}$ of a family $\nu_\varepsilon$ supported on $\Sigma_{C, \varepsilon}$
as $\varepsilon \to 0^+$ satisfies $\nu_{1/\infty}(C) = 1$ and $\mathrm{supp}(\nu_{1/\infty})
\subseteq C$. -/
theorem support_mapClusterPt_conformal [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsCompact C)
    {ν : ℝ → ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    {ν_lim : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (hsupp : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (ν ε : Measure (Dynamics.OneSidedMarkovSpace T)) (maxInvNbhd T C ε) = 1)
    (hclust : MapClusterPt ν_lim (𝓝[>] (0 : ℝ)) ν) :
    (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) C = 1 ∧
      (∀ x ∉ C, ∃ ε₁ > 0,
        (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) {y | sftDist x y < ε₁} = 0) ∧
      (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C ∧
      interior (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C :=
  support_mapClusterPt_conformal_filter hC tendsto_id hsupp hclust

/-- Lemma `lem-accunueps` (Section 3.1, lines 827–837, arbitrary sequence cluster-point form):
for any sequence $\varepsilon_m > 0$ with $\varepsilon_m \to 0$, any weak* cluster point
$\nu_{1/\infty}$ of $\nu_m$ supported on $\Sigma_{C, \varepsilon_m}$ has support in $C$. -/
theorem support_clusterPt_conformal_seq [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsCompact C)
    {ε : ℕ → ℝ} (hε_pos : ∀ m : ℕ, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0))
    {ν_seq : ℕ → ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    {ν_lim : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (hsupp : ∀ m : ℕ,
      (ν_seq m : Measure (Dynamics.OneSidedMarkovSpace T)) (maxInvNbhd T C (ε m)) = 1)
    (hclust : MapClusterPt ν_lim atTop ν_seq) :
    (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) C = 1 ∧
      (∀ x ∉ C, ∃ ε₁ > 0,
        (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) {y | sftDist x y < ε₁} = 0) ∧
      (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C ∧
      interior (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C :=
  support_mapClusterPt_conformal_filter hC
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_lim
      (.of_forall fun m ↦ hε_pos m))
    (.of_forall hsupp) hclust

/-- Lemma `lem-accunueps` (Section 3.1, lines 827–837): any weak* limit $\nu_{1/\infty}$ of
probability measures $\nu_m$ supported on $\Sigma_{C, 1/(m+1)}$ has full mass on $C$ and
$\mathrm{supp}(\nu_{1/\infty}) \subseteq C$. -/
theorem support_weakLimit_conformal [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsCompact C)
    {ν_seq : ℕ → ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    {ν_lim : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T)}
    (hsupp : ∀ m : ℕ,
      (ν_seq m : Measure (Dynamics.OneSidedMarkovSpace T))
        (maxInvNbhd T C (1 / (m + 1 : ℝ))) = 1)
    (htendsto : Tendsto ν_seq atTop (𝓝 ν_lim)) :
    (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) C = 1 ∧
      (∀ x ∉ C, ∃ ε₁ > 0,
        (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)) {y | sftDist x y < ε₁} = 0) ∧
      (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C ∧
      interior (ν_lim : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C :=
  support_clusterPt_conformal_seq hC (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    hsupp htendsto.mapClusterPt

/-- Lemma `lem-antecompo2` (Section 3.1, lines 849–861): on a primitive finite-alphabet SFT, if
$B(C, \varepsilon_0) \ne X$, there exists a uniform $N_0 \ge 1$ such that every
$x \in \Sigma_{C, \varepsilon_0}$ admits an $N_0$-preimage $x' \notin B(C, \varepsilon_0)$
(hence $x' \notin \Sigma_{C, \varepsilon_0}$). -/
theorem exists_escape_time_of_ssubset [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {C : Set (Dynamics.OneSidedMarkovSpace T)}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hne_univ : sftNbhd C ε₀ ≠ Set.univ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x ∈ maxInvNbhd T C ε₀,
      ∃ x' : Dynamics.OneSidedMarkovSpace T,
        (Dynamics.oneSidedMarkovShift T)^[N₀] x' = x ∧
        x' ∉ sftNbhd C ε₀ ∧ x' ∉ maxInvNbhd T C ε₀ := by
  have hex : ∃ z₀ : Dynamics.OneSidedMarkovSpace T, z₀ ∉ sftNbhd C ε₀ := by
    by_contra h; push Not at h; exact hne_univ (eq_univ_of_forall h)
  obtain ⟨z₀, hz₀⟩ := hex
  obtain ⟨k, hball⟩ :=
    exists_sftBall_pow_subset_of_isOpen (isClopen_sftNbhd C hε₀).1.isOpen_compl hz₀
  obtain ⟨_, r, hr_pos, hr⟩ := hprim
  refine ⟨k + r, by omega, fun x _ ↦ ?_⟩
  obtain ⟨v, hv_adm, hv0, hvl⟩ := Dynamics.exists_isMarkovWord_of_pow_pos (hr (z₀.1 k) (x.1 0))
  let seq : ℕ → ι := fun j ↦
    if h1 : j < k then z₀.1 j
    else if h2 : j < k + r then v ⟨j - k, by omega⟩
    else x.1 (j - (k + r))
  have hseq_adm : Dynamics.IsOneSidedMarkovAdmissible T seq := by
    rw [Dynamics.isOneSidedMarkovAdmissible_iff]; intro j; dsimp only [seq]
    by_cases h1 : j + 1 < k
    · rw [dite_eq_left (by omega : j < k), dite_eq_left h1]; exact z₀.2 j
    · by_cases h1e : j + 1 = k
      · rw [dite_eq_left (by omega : j < k), dite_eq_right h1,
          dite_eq_left (by omega : j + 1 < k + r)]
        rw [show (⟨j + 1 - k, by omega⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp; omega),
          hv0, ← h1e]; exact z₀.2 j
      · by_cases h2 : j + 1 < k + r
        · rw [dite_eq_right (by omega : ¬ j < k), dite_eq_left (by omega : j < k + r),
            dite_eq_right h1, dite_eq_left h2]
          have hstep := hv_adm ⟨j - k, by omega⟩
          rwa [show (⟨j - k, by omega⟩ : Fin r).succ = ⟨j + 1 - k, by omega⟩ from
            Fin.ext (by simp; omega)] at hstep
        · by_cases h2e : j + 1 = k + r
          · rw [dite_eq_right (by omega : ¬ j < k), dite_eq_left (by omega : j < k + r),
              dite_eq_right h1, dite_eq_right h2, show j + 1 - (k + r) = 0 by omega]
            have hstep := hv_adm ⟨r - 1, by omega⟩
            rw [show (⟨r - 1, by omega⟩ : Fin r).castSucc = ⟨j - k, by omega⟩ from
              Fin.ext (by simp; omega),
              show (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r from
              Fin.ext (by simp; omega), hvl] at hstep; exact hstep
          · rw [dite_eq_right (by omega : ¬ j < k), dite_eq_right (by omega : ¬ j < k + r),
              dite_eq_right h1, dite_eq_right h2, show j + 1 - (k + r) = j - (k + r) + 1 by omega]
            exact x.2 (j - (k + r))
  let x' : Dynamics.OneSidedMarkovSpace T := ⟨seq, hseq_adm⟩
  have hdist_lt : sftDist z₀ x' < (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [sftDist_lt_pow_iff]; intro j hj; dsimp only [x', seq]
    by_cases hjk : j < k
    · rw [dite_eq_left hjk]
    · have hjeq : j = k := by omega
      subst hjeq
      rw [dite_eq_right (lt_irrefl j), dite_eq_left (by omega : j < j + r),
        show (⟨j - j, by omega⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp), hv0]
  refine ⟨x', ?_, fun hx' ↦ hball hdist_lt hx', fun hx'_max ↦ hball hdist_lt (hx'_max 0)⟩
  ext m; rw [Dynamics.oneSidedMarkovShift_iterate_val_apply]; dsimp only [x', seq]
  rw [dite_eq_right (by omega : ¬ m + (k + r) < k),
    dite_eq_right (by omega : ¬ m + (k + r) < k + r), Nat.add_sub_cancel]

end WeakLimitAndEscape

section NbhdTransferOp

/-- Restricted Ruelle transfer operator for the zero potential on a subset $K \subseteq \Sigma_T^+$
(Section 3.1, line 911):
$(\mathcal{L}_K \varphi)(x) = \sum_{a : \iota,\ T(a, x_0),\ a \cdot x \in K} \varphi(a \cdot x)$. -/
noncomputable def nbhdTransferOp {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (K : Set (Dynamics.OneSidedMarkovSpace T))
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x : Dynamics.OneSidedMarkovSpace T) : ℝ := by
  classical
  exact ∑ a : ι,
    if ha : T a (x.1 0) then
      if Dynamics.oneSidedMarkovCons a x ha ∈ K then
        φ (Dynamics.oneSidedMarkovCons a x ha)
      else 0
    else 0

lemma nbhdTransferOp_def {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (K : Set (Dynamics.OneSidedMarkovSpace T))
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x : Dynamics.OneSidedMarkovSpace T) :
    nbhdTransferOp T K φ x =
      (by
        classical
        exact ∑ a : ι,
          if ha : T a (x.1 0) then
            if Dynamics.oneSidedMarkovCons a x ha ∈ K then
              φ (Dynamics.oneSidedMarkovCons a x ha)
            else 0
          else 0) := by
  unfold nbhdTransferOp; rfl

lemma nbhdTransferOp_apply {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (K : Set (Dynamics.OneSidedMarkovSpace T))
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x : Dynamics.OneSidedMarkovSpace T) :
    nbhdTransferOp T K φ x =
      (by
        classical
        exact ∑ a : ι,
          if ha : T a (x.1 0) then
            if Dynamics.oneSidedMarkovCons a x ha ∈ K then
              φ (Dynamics.oneSidedMarkovCons a x ha)
            else 0
          else 0) :=
  nbhdTransferOp_def T K φ x


end NbhdTransferOp

end Papers.arxiv_2501_10932
