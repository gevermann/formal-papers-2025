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


public import Papers.arxiv_2501_10932.Neighborhoods

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Zero-Potential Eigenmeasure on Shifts of Finite Type (`arXiv:2501.10932`)

Constructs a conformal Borel probability eigenmeasure for the zero-potential transfer operator on
any nonempty one-sided topological Markov shift via Cesàro-type dual transfer iterates and the
Riesz–Markov–Kakutani representation theorem.

## Source correspondence
- `main.tex`:
  - Section 3.1 (lines 821, 910–917): auxiliary eigenmeasure construction
    `exists_zeroPotential_eigenmeasure` for the zero potential on a finite-alphabet SFT.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2501_10932

section ZeroPotentialEigenmeasure

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (E : Set α) :
    (∑ b ∈ s, μ b) E = ∑ b ∈ s, μ b E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma exists_diagonal_subseq_convergent (f : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ m n, f m n ∈ Set.Icc (-B m) (B m)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ m : ℕ, ∃ l : ℝ, Tendsto (fun k ↦ f m (r k)) atTop (𝓝 l) := by
  obtain ⟨l, _, r, hr, hl⟩ :=
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc).tendsto_subseq (fun k m ↦ hB m k)
  exact ⟨r, hr, fun m ↦ ⟨l m, tendsto_pi_nhds.mp hl m⟩⟩

private lemma exists_probMeasure_of_continuousMap_limit {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (L : C(K, ℝ) → ℝ)
    (hL_add : ∀ g₁ g₂ : C(K, ℝ), L (g₁ + g₂) = L g₁ + L g₂)
    (hL_smul : ∀ (c : ℝ) (g : C(K, ℝ)), L (c • g) = c * L g)
    (hL_mono : ∀ ⦃g₁ g₂ : C(K, ℝ)⦄, g₁ ≤ g₂ → L g₁ ≤ L g₂)
    (hL_one : L 1 = 1) :
    ∃ μ : ProbabilityMeasure K, ∀ g : C(K, ℝ), ∫ z, g z ∂(μ : Measure K) = L g := by
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ L g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ hL_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ hL_smul c g.toContinuousMap
      monotone' := fun _ _ hle ↦ hL_mono hle }
  let μ_meas : Measure K := RealRMK.rieszMeasure Λ
  have hμ_prob : IsProbabilityMeasure μ_meas := ⟨by
    have hreal : μ_meas.real Set.univ = 1 := by
      let oneCc : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
      have h1 : ∫ y, oneCc y ∂μ_meas = Λ oneCc := RealRMK.integral_rieszMeasure Λ oneCc
      have h2 : ∫ y, oneCc y ∂μ_meas = μ_meas.real Set.univ := by
        change ∫ _y : K, (1 : ℝ) ∂μ_meas = μ_meas.real Set.univ; simp
      rw [← h2, h1]; exact hL_one
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal⟩
  exact ⟨⟨μ_meas, hμ_prob⟩,
    fun g ↦ RealRMK.integral_rieszMeasure Λ ⟨g, HasCompactSupport.of_compactSpace g⟩⟩

private lemma exists_tendsto_of_dense_approx {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (u : ℕ → C(K, ℝ) → ℝ)
    (hdist : ∀ (k : ℕ) (g d : C(K, ℝ)), |u k g - u k d| ≤ dist g d)
    {D : Set C(K, ℝ)} (hD : Dense D)
    (hconv : ∀ d ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ u k d) atTop (𝓝 l))
    (g : C(K, ℝ)) :
    ∃ l : ℝ, Tendsto (fun k ↦ u k g) atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨d, hgd, hdD⟩ := Metric.dense_iff.mp hD g (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hgd
  obtain ⟨l, hl⟩ := hconv d hdD
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have h2 : |u k₁ d - u k₂ d| < ε / 3 := by simpa [Real.dist_eq] using hN k₁ hk₁ k₂ hk₂
  rw [Real.dist_eq]
  have h3 := (abs_add_le (u k₁ g - u k₁ d + (u k₁ d - u k₂ d)) (u k₂ d - u k₂ g)).trans
    (add_le_add (abs_add_le (u k₁ g - u k₁ d) (u k₁ d - u k₂ d)) le_rfl)
  rw [show u k₁ g - u k₂ g = (u k₁ g - u k₁ d + (u k₁ d - u k₂ d)) + (u k₂ d - u k₂ g) by ring]
  have hd1 := hdist k₁ g d
  have hd2 : |u k₂ d - u k₂ g| ≤ dist g d := by rw [abs_sub_comm]; exact hdist k₂ g d
  linarith

/-- Sequential weak* compactness of Borel probability measures on any compact metrizable
(compact Hausdorff second-countable) space `K`. -/
theorem exists_weakLimit_probMeasure {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (μ_seq : ℕ → ProbabilityMeasure K) :
    ∃ (μ_lim : ProbabilityMeasure K) (sub : ℕ → ℕ),
      StrictMono sub ∧ Tendsto (μ_seq ∘ sub) atTop (𝓝 μ_lim) := by
  let supBd (g : C(K, ℝ)) : ℝ :=
    sSup (Set.range fun x : K ↦ |g x|)
  have hsupBd (g : C(K, ℝ)) (z : K) : |g z| ≤ supBd g :=
    le_csSup ((isCompact_range g.continuous.abs).bddAbove) ⟨z, rfl⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
  have hD_ne : D.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, dense_iff_closure_eq, closure_empty] at hD_dense; exact Set.empty_ne_univ hD_dense
  obtain ⟨e, he_surj⟩ := hD_count.exists_eq_range hD_ne
  obtain ⟨r, hr_mono, hr_conv⟩ := exists_diagonal_subseq_convergent
    (fun m k ↦ ∫ z, e m z ∂(μ_seq k : Measure K)) (fun m ↦ supBd (e m)) fun m k ↦ by
      rw [Set.mem_Icc, ← abs_le]
      calc |∫ z, e m z ∂(μ_seq k : Measure K)|
          ≤ ∫ z, |e m z| ∂(μ_seq k : Measure K) := abs_integral_le_integral_abs
        _ ≤ ∫ _z : K, supBd (e m) ∂(μ_seq k : Measure K) := integral_mono_of_nonneg
            (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) (.of_forall (hsupBd (e m)))
        _ = supBd (e m) := by simp
  have hall_conv : ∀ g : C(K, ℝ),
      ∃ l : ℝ, Tendsto (fun k ↦ ∫ z, g z ∂(μ_seq (r k) : Measure K)) atTop (𝓝 l) :=
    exists_tendsto_of_dense_approx (fun k g ↦ ∫ z, g z ∂(μ_seq (r k) : Measure K))
      (fun k g d ↦ by
        rw [← integral_sub
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
          (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d))]
        calc |∫ z, (g z - d z) ∂(μ_seq (r k) : Measure K)|
            ≤ ∫ z, |g z - d z| ∂(μ_seq (r k) : Measure K) := abs_integral_le_integral_abs
          _ ≤ ∫ _z : K, dist g d ∂(μ_seq (r k) : Measure K) :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (.of_forall fun z ↦ by
                  simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := d) z)
          _ = dist g d := by simp)
      hD_dense (fun d hdD ↦ by rw [he_surj] at hdD; obtain ⟨m, rfl⟩ := hdD; exact hr_conv m)
  let L : C(K, ℝ) → ℝ := fun g ↦ limUnder atTop (fun k ↦ ∫ z, g z ∂(μ_seq (r k) : Measure K))
  have hL : ∀ g : C(K, ℝ), Tendsto (fun k ↦ ∫ z, g z ∂(μ_seq (r k) : Measure K)) atTop (𝓝 (L g)) :=
    fun g ↦ tendsto_nhds_limUnder (hall_conv g)
  obtain ⟨μ, hμ_rep⟩ := exists_probMeasure_of_continuousMap_limit L
    (fun g₁ g₂ ↦ tendsto_nhds_unique (hL (g₁ + g₂)) (((hL g₁).add (hL g₂)).congr fun k ↦
      (integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g₂))).symm))
    (fun c g ↦ tendsto_nhds_unique (hL (c • g))
      (((hL g).const_mul c).congr fun k ↦ (integral_smul c g).symm))
    (fun g₁ g₂ hle ↦ le_of_tendsto_of_tendsto' (hL g₁) (hL g₂) fun k ↦
      integral_mono
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₂)) hle)
    (tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr fun _ ↦ by simp))
  refine ⟨μ, r, hr_mono, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_⟩
  let gC : C(K, ℝ) := ⟨f, f.continuous⟩
  rw [show (∫ ω, f ω ∂(μ : Measure K)) = ∫ ω, gC ω ∂(μ : Measure K) from rfl, hμ_rep gC]
  exact hL gC

lemma isClopen_sftCoordPred {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T₀ : A → A → Prop) (P : A → Prop) :
    IsClopen {z : Dynamics.OneSidedMarkovSpace T₀ | P (z.1 0)} :=
  ⟨((isClosed_discrete _).preimage (continuous_apply 0)).preimage continuous_subtype_val,
   ((isOpen_discrete _).preimage (continuous_apply 0)).preimage continuous_subtype_val⟩

private lemma isClopen_sftPrefix {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T₀ : A → A → Prop) (n : ℕ) (w : Fin n → A) :
    IsClopen {z : Dynamics.OneSidedMarkovSpace T₀ | Dynamics.IsOneSidedPrefix T₀ n z w} := by
  cases n with
  | zero =>
    rw [show {z : Dynamics.OneSidedMarkovSpace T₀ | Dynamics.IsOneSidedPrefix T₀ 0 z w} =
      Set.univ by ext z; simp [Dynamics.isOneSidedPrefix_iff]]; exact isClopen_univ
  | succ m =>
    by_cases hw : ∀ j : Fin m, T₀ (w j.castSucc) (w j.succ)
    · rw [show {z : Dynamics.OneSidedMarkovSpace T₀ | Dynamics.IsOneSidedPrefix T₀ (m + 1) z w} =
        {z : Dynamics.OneSidedMarkovSpace T₀ | T₀ (w (Fin.last m)) (z.1 0)} by
        ext z; simp only [Set.mem_ofPred_eq, Dynamics.isOneSidedPrefix_iff, Nat.add_sub_cancel,
          Nat.succ_pos, forall_true_left]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ hw ⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩⟩]
      exact isClopen_sftCoordPred T₀ (T₀ (w (Fin.last m)))
    · have hemp :
          {z : Dynamics.OneSidedMarkovSpace T₀ | Dynamics.IsOneSidedPrefix T₀ (m + 1) z w} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Dynamics.isOneSidedPrefix_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h1 _ ↦ hw fun j ↦ h1 j.1 (Nat.succ_lt_succ j.isLt)
      rw [hemp]; exact isClopen_empty

private lemma continuous_consBranch {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T₀ : A → A → Prop) (a : A) :
    Continuous (by
      classical
      exact fun y : Dynamics.OneSidedMarkovSpace T₀ ↦
        if h : T₀ a (y.1 0) then Dynamics.oneSidedMarkovCons a y h else y) := by
  classical
  let X₀ := Dynamics.OneSidedMarkovSpace T₀
  let S : Set X₀ := {y : X₀ | T₀ a (y.1 0)}
  have hS_clopen : IsClopen S := isClopen_sftCoordPred T₀ (T₀ a)
  let g : X₀ → X₀ := fun y ↦
    if h : T₀ a (y.1 0) then Dynamics.oneSidedMarkovCons a y h else y
  have hgS : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Continuous.subtype_mk (continuous_pi fun k ↦ match k with
      | 0 => continuous_const
      | r + 1 => (continuous_apply r).comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun y : S ↦ fun k ↦ by cases k with | zero => exact y.2 | succ r => exact y.1.2 r)
      : Continuous (fun y : S ↦ (⟨fun k : ℕ ↦ Nat.casesOn k a fun r ↦ y.1.1 r, _⟩ : X₀))).congr
      fun y ↦ ?_
    ext k; rw [show S.domRestrict g y = Dynamics.oneSidedMarkovCons a y.1 y.2 from dite_eq_left y.2]
    cases k <;> simp [Dynamics.oneSidedMarkovCons_def]
  have hgSc : ContinuousOn g Sᶜ := continuousOn_id.congr fun y hy ↦ dite_eq_right hy
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y ∈ S
  · exact (hgS y hy).continuousAt (hS_clopen.2.mem_nhds hy)
  · exact (hgSc y hy).continuousAt (hS_clopen.1.isOpen_compl.mem_nhds hy)

/-- Prepends each letter of `w : Fin n → A` recursively to `z` whenever admissible, keeping the
current suffix otherwise. -/
noncomputable def branchWordCons {A : Type*} (T₀ : A → A → Prop) :
    (n : ℕ) → (Fin n → A) → Dynamics.OneSidedMarkovSpace T₀ → Dynamics.OneSidedMarkovSpace T₀
  | 0, _, z => z
  | m + 1, w, z => by
    classical
    exact let tail := branchWordCons T₀ m (Fin.tail w) z
      if h : T₀ (w 0) (tail.1 0) then Dynamics.oneSidedMarkovCons (w 0) tail h else tail

@[simp] lemma branchWordCons_zero {A : Type*} (T₀ : A → A → Prop) (w : Fin 0 → A)
    (x : Dynamics.OneSidedMarkovSpace T₀) :
    branchWordCons T₀ 0 w x = x := by simp [branchWordCons]

lemma continuous_branchWordCons {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T₀ : A → A → Prop) (n : ℕ) (w : Fin n → A) :
    Continuous (branchWordCons T₀ n w) := by
  induction n with
  | zero => exact continuous_id
  | succ m ih => exact (continuous_consBranch T₀ (w 0)).comp (ih (Fin.tail w))

lemma branchWordCons_one {A : Type*} (T₀ : A → A → Prop) (a : A)
    (x : Dynamics.OneSidedMarkovSpace T₀) (ha : T₀ a (x.1 0)) :
    branchWordCons T₀ 1 (fun _ ↦ a) x = Dynamics.oneSidedMarkovCons a x ha := by
  classical
  simp only [branchWordCons]; exact dite_eq_left ha

lemma branchWordCons_eq_oneSidedPrefixCons {A : Type*} {T₀ : A → A → Prop}
    {n : ℕ} {z : Dynamics.OneSidedMarkovSpace T₀} {w : Fin n → A}
    (hw : Dynamics.IsOneSidedPrefix T₀ n z w) :
    branchWordCons T₀ n w z = Dynamics.oneSidedPrefixCons w z hw := by
  induction n with
  | zero => ext k; simp [branchWordCons, Dynamics.oneSidedPrefixCons_val_of_ge]
  | succ m ih =>
    have hw_tail : Dynamics.IsOneSidedPrefix T₀ m z (Fin.tail w) := by
      rw [Dynamics.isOneSidedPrefix_iff] at hw ⊢
      refine ⟨fun i hi ↦ ?_, fun hm ↦ ?_⟩
      · simpa [Fin.tail] using hw.1 (i + 1) (by omega)
      · simpa [Fin.tail, show m - 1 + 1 = m by omega] using hw.2 (Nat.succ_pos m)
    have htail_eq := ih hw_tail
    have hstep0 : T₀ (w 0) ((branchWordCons T₀ m (Fin.tail w) z).1 0) := by
      rw [htail_eq]; cases m with
      | zero =>
        rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ (le_rfl : 0 ≤ 0)]
        simpa using (Dynamics.isOneSidedPrefix_iff.mp hw).2 (Nat.succ_pos 0)
      | succ r =>
        rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.succ_pos r)]
        simpa [Fin.tail] using (Dynamics.isOneSidedPrefix_iff.mp hw).1 0 (by omega)
    dsimp only [branchWordCons]; rw [dite_eq_left hstep0]; ext k; cases k with
    | zero =>
      rw [Dynamics.oneSidedMarkovCons_val_zero,
        Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.succ_pos m)]; rfl
    | succ r =>
      simp only [Dynamics.oneSidedMarkovCons_def, htail_eq]
      by_cases hr : r < m
      · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hr,
          Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.succ_lt_succ hr)]; rfl
      · have hge1 : m ≤ r := not_lt.mp hr
        rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge1,
          Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ (Nat.succ_le_succ hge1)]
        simp [Nat.succ_sub_succ]

private lemma continuous_sftTransferOp_zero {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] (T₀ : A → A → Prop)
    {g : Dynamics.OneSidedMarkovSpace T₀ → ℝ} (hg : Continuous g) :
    Continuous (Dynamics.sftTransferOp T₀ 0 g) := by
  classical
  have heq : Dynamics.sftTransferOp T₀ 0 g = fun x ↦
      ∑ a : A, if h : T₀ a (x.1 0) then g (Dynamics.oneSidedMarkovCons a x h) else 0 := by
    ext x; rw [Dynamics.sftTransferOp_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : T₀ a (x.1 0)
    · rw [dite_eq_left ha, dite_eq_left ha]; simp only [Pi.zero_apply, Real.exp_zero, one_mul]
    · rw [dite_eq_right ha, dite_eq_right ha]
  rw [heq]
  have hterm_cont (a : A) : Continuous (fun x : Dynamics.OneSidedMarkovSpace T₀ ↦
      if h : T₀ a (x.1 0) then g (Dynamics.oneSidedMarkovCons a x h) else 0) := by
    let S : Set (Dynamics.OneSidedMarkovSpace T₀) := {x | T₀ a (x.1 0)}
    have hS : IsClopen S := isClopen_sftCoordPred T₀ (T₀ a)
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ S
    · have hc : ContinuousOn (fun y : Dynamics.OneSidedMarkovSpace T₀ ↦
          if h : T₀ a (y.1 0) then g (Dynamics.oneSidedMarkovCons a y h) else 0) S :=
        (hg.comp (continuous_consBranch T₀ a)).continuousOn.congr fun y hy ↦ by
          dsimp only [Function.comp_apply]
          have h1 : (if h : T₀ a (y.1 0) then Dynamics.oneSidedMarkovCons a y h else y) =
              Dynamics.oneSidedMarkovCons a y hy := dite_eq_left hy
          have h2 : (if h : T₀ a (y.1 0) then g (Dynamics.oneSidedMarkovCons a y h) else 0) =
              g (Dynamics.oneSidedMarkovCons a y hy) := dite_eq_left hy
          exact h2.trans (congrArg g h1.symm)
      exact (hc x hx).continuousAt (hS.2.mem_nhds hx)
    · have hc : ContinuousOn (fun y : Dynamics.OneSidedMarkovSpace T₀ ↦
          if h : T₀ a (y.1 0) then g (Dynamics.oneSidedMarkovCons a y h) else 0) Sᶜ :=
        continuousOn_const.congr fun y hy ↦ dite_eq_right hy
      exact (hc x hx).continuousAt (hS.1.isOpen_compl.mem_nhds hx)
  have hsum_cont : ∀ s : Finset A, Continuous fun x : Dynamics.OneSidedMarkovSpace T₀ ↦
      ∑ a ∈ s, if h : T₀ a (x.1 0) then g (Dynamics.oneSidedMarkovCons a x h) else 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm_cont a).add ih
  exact hsum_cont Finset.univ

private lemma integral_finset_sum_meas {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (hfin : ∀ b ∈ s, IsFiniteMeasure (μ b))
    {f : α → ℝ} (hf : Measurable f) (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(∑ b ∈ s, μ b) = ∑ b ∈ s, ∫ x, f x ∂(μ b) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : IsFiniteMeasure (μ a) := hfin a (Finset.mem_insert_self a t)
    have hft : IsFiniteMeasure (∑ b ∈ t, μ b) := ⟨by
      rw [measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun b hb ↦
        @measure_lt_top _ _ _ (hfin b (Finset.mem_insert_of_mem hb)) Set.univ⟩
    have hint (ν : Measure α) (hν : IsFiniteMeasure ν) : Integrable f ν := by
      have _ := hν
      exact Integrable.of_bound hf.aestronglyMeasurable B
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))
    rw [integral_add_measure (hint _ hfa) (hint _ hft),
      ih fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)]

private lemma integral_finset_sum_fun {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : Measure α) (f : β → α → ℝ) (hint : ∀ b ∈ s, Integrable (f b) μ) :
    (∑ b ∈ s, ∫ x, f b x ∂μ) = ∫ x, ∑ b ∈ s, f b x ∂μ := by
  classical
  have hboth : ∀ (s : Finset β), (∀ b ∈ s, Integrable (f b) μ) →
      ((∑ b ∈ s, ∫ x, f b x ∂μ) = ∫ x, ∑ b ∈ s, f b x ∂μ) ∧
      Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a t ha ih =>
      intro hint'
      obtain ⟨heq, hint_t⟩ := ih fun b hb ↦ hint' b (Finset.mem_insert_of_mem hb)
      have hfa := hint' a (Finset.mem_insert_self a t)
      have hsum_eq : (fun x ↦ ∑ b ∈ insert a t, f b x) = fun x ↦ f a x + ∑ b ∈ t, f b x :=
        funext fun x ↦ Finset.sum_insert ha
      refine ⟨?_, hsum_eq ▸ hfa.add hint_t⟩
      rw [Finset.sum_insert ha, heq, hsum_eq, integral_add hfa hint_t]
  exact (hboth s hint).1

private lemma sftTransferOp_zero_iterate_one_eq_card {A : Type*} [Fintype A]
    (T₀ : A → A → Prop) (n : ℕ) (z : Dynamics.OneSidedMarkovSpace T₀)
    [DecidablePred (Dynamics.IsOneSidedPrefix T₀ n z)] :
    (Dynamics.sftTransferOp T₀ 0)^[n] (fun _ ↦ 1) z =
      ((Finset.univ.filter fun w : Fin n → A ↦ Dynamics.IsOneSidedPrefix T₀ n z w).card : ℝ) := by
  rw [Dynamics.sftTransferOp_iterate_eq_sum_prefixes]
  have h1 : ∀ w ∈ (Finset.univ : Finset (Fin n → A)),
      (if hw : Dynamics.IsOneSidedPrefix T₀ n z w then
        Real.exp (birkhoffSum (Dynamics.oneSidedMarkovShift T₀) 0 n
          (Dynamics.oneSidedPrefixCons w z hw)) * 1 else 0) =
      if Dynamics.IsOneSidedPrefix T₀ n z w then (1 : ℝ) else 0 := by
    intro w _; by_cases hw : Dynamics.IsOneSidedPrefix T₀ n z w
    · rw [dite_eq_left hw, ite_eq_left hw]; simp [birkhoffSum]
    · rw [dite_eq_right hw, ite_eq_right hw]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]; simp [nsmul_eq_mul]

lemma sftPartitionSum_zero_bounds {A : Type*} [Fintype A]
    (T₀ : A → A → Prop) [hne : Nonempty (Dynamics.OneSidedMarkovSpace T₀)] (n : ℕ) :
    1 ≤ Dynamics.sftPartitionSum T₀ 0 n ∧
    Dynamics.sftPartitionSum T₀ 0 n ≤ (subshiftWordCount T₀ Set.univ n : ℝ) ∧
    (subshiftWordCount T₀ Set.univ n : ℝ) ≤
      (Fintype.card A : ℝ) * Dynamics.sftPartitionSum T₀ 0 n := by
  classical
  have hZ_bdd : BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace T₀ ↦
      (Dynamics.sftTransferOp T₀ 0)^[n] (fun _ ↦ 1) z) :=
    Dynamics.bddAbove_sftTransferOp_iterate_one
      (ψ := (0 : Dynamics.OneSidedMarkovSpace T₀ → ℝ)) (fun _ ↦ le_rfl) n
  have h1_le_Z : 1 ≤ Dynamics.sftPartitionSum T₀ 0 n := by
    obtain ⟨z₀⟩ := hne
    let w₀ : Fin n → A := fun j ↦ z₀.1 j.1
    let z₁ : Dynamics.OneSidedMarkovSpace T₀ := (Dynamics.oneSidedMarkovShift T₀)^[n] z₀
    have hw₀ : Dynamics.IsOneSidedPrefix T₀ n z₁ w₀ := by
      rw [Dynamics.isOneSidedPrefix_iff]
      refine ⟨fun i hi ↦ z₀.2 i, fun hn ↦ ?_⟩
      dsimp only [z₁]; rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add]
      simpa [w₀, Nat.sub_add_cancel hn] using z₀.2 (n - 1)
    have h1 : 1 ≤ (Dynamics.sftTransferOp T₀ 0)^[n] (fun _ ↦ 1) z₁ := by
      rw [sftTransferOp_zero_iterate_one_eq_card]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ w₀, hw₀⟩⟩)
    exact h1.trans (le_csSup hZ_bdd ⟨z₁, rfl⟩)
  refine ⟨h1_le_Z, ?_, ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩; change (Dynamics.sftTransferOp T₀ 0)^[n] (fun _ ↦ 1) z ≤ _
    rw [sftTransferOp_zero_iterate_one_eq_card, subshiftWordCount_def,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
      (fun w : {w : Fin n → A // Dynamics.IsOneSidedPrefix T₀ n z w} ↦
        (⟨w.1, ⟨Dynamics.oneSidedPrefixCons w.1 z w.2,
          trivial, fun j ↦ Dynamics.oneSidedPrefixCons_val_of_lt w.1 z _ j.2⟩⟩ :
          {w : Fin n → A // IsSubshiftWord T₀ Set.univ n w}))
      (fun w₁ w₂ h ↦ by cases w₁; cases w₂; cases h; rfl))
  · let A_pos : Finset A := Finset.univ.filter fun a : A ↦
      ∃ z : Dynamics.OneSidedMarkovSpace T₀, z.1 0 = a
    choose z_of hz_of using fun a : {a : A // a ∈ A_pos} ↦ (Finset.mem_filter.mp a.2).2
    let inj : {w : Fin n → A // IsSubshiftWord T₀ Set.univ n w} →
        Σ a : {a : A // a ∈ A_pos},
          {w : Fin n → A // Dynamics.IsOneSidedPrefix T₀ n (z_of a) w} :=
      fun w ↦
        let y := w.2.choose
        let z₁ := (Dynamics.oneSidedMarkovShift T₀)^[n] y
        let a : {a : A // a ∈ A_pos} :=
          ⟨z₁.1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z₁, rfl⟩⟩⟩
        ⟨a, ⟨w.1, by
          rw [Dynamics.isOneSidedPrefix_iff]
          refine ⟨fun i hi ↦ ?_, fun hn ↦ ?_⟩
          · rw [← w.2.choose_spec.2 ⟨i, by omega⟩, ← w.2.choose_spec.2 ⟨i + 1, hi⟩]
            exact y.2 i
          · rw [hz_of a]; dsimp only [a, z₁]
            rw [← w.2.choose_spec.2 ⟨n - 1, by omega⟩,
              Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add]
            simpa [y, Nat.sub_add_cancel hn] using y.2 (n - 1)⟩⟩
    rw [subshiftWordCount_def]
    have hcard_le : (Nat.card {w : Fin n → A // IsSubshiftWord T₀ Set.univ n w} : ℝ) ≤
        ∑ a : {a : A // a ∈ A_pos},
          (Nat.card {w : Fin n → A // Dynamics.IsOneSidedPrefix T₀ n (z_of a) w} : ℝ) := by
      have h1 := Nat.card_le_card_of_injective inj fun w₁ w₂ h ↦
        Subtype.ext (congrArg (fun p ↦ p.2.1) h)
      rw [Nat.card_sigma] at h1; exact_mod_cast h1
    refine hcard_le.trans ?_
    have hterm (a : {a : A // a ∈ A_pos}) :
        (Nat.card {w : Fin n → A // Dynamics.IsOneSidedPrefix T₀ n (z_of a) w} : ℝ) ≤
          Dynamics.sftPartitionSum T₀ 0 n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sftTransferOp_zero_iterate_one_eq_card]
      exact le_csSup hZ_bdd ⟨z_of a, rfl⟩
    calc ∑ a : {a : A // a ∈ A_pos},
          (Nat.card {w : Fin n → A // Dynamics.IsOneSidedPrefix T₀ n (z_of a) w} : ℝ)
        ≤ ∑ _a : {a : A // a ∈ A_pos}, Dynamics.sftPartitionSum T₀ 0 n :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (Fintype.card {a : A // a ∈ A_pos} : ℝ) * Dynamics.sftPartitionSum T₀ 0 n := by
          simp [nsmul_eq_mul]
      _ ≤ (Fintype.card A : ℝ) * Dynamics.sftPartitionSum T₀ 0 n :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Fintype.card_subtype_le _)) (zero_le_one.trans h1_le_Z)

theorem exists_zeroPotential_eigenmeasure {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (T₀ : A → A → Prop) [hne : Nonempty (Dynamics.OneSidedMarkovSpace T₀)] :
    ∃ μ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T₀),
      ∀ g : Dynamics.OneSidedMarkovSpace T₀ → ℝ, Continuous g →
        Real.exp (Dynamics.sftTopologicalPressure T₀ 0) *
          ∫ z, g z ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T₀)) =
        ∫ z, Dynamics.sftTransferOp T₀ 0 g z ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T₀)) := by
  classical
  let X₀ := Dynamics.OneSidedMarkovSpace T₀
  let L₀ := Dynamics.sftTransferOp T₀ 0
  let h₀ := Dynamics.sftTopologicalPressure T₀ 0
  let lam := Real.exp h₀
  let supBd (g : C(X₀, ℝ)) : ℝ :=
    ((BoundedContinuousFunction.mkOfCompact g).isBounded_range.subset_closedBall 0).choose
  have hsupBd (g : C(X₀, ℝ)) (z : X₀) : |g z| ≤ supBd g := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      ((BoundedContinuousFunction.mkOfCompact g).isBounded_range.subset_closedBall
        0).choose_spec (Set.mem_range_self z)
  let A_pos : Finset A := Finset.univ.filter fun a : A ↦ ∃ z : X₀, z.1 0 = a
  have hA_ne : A_pos.Nonempty := ⟨(Classical.arbitrary X₀).1 0,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Classical.arbitrary X₀, rfl⟩⟩⟩
  let ASub := {a : A // a ∈ A_pos}
  choose z_of hz_of using fun a : ASub ↦ (Finset.mem_filter.mp a.2).2
  let m₀ : Measure X₀ := (A_pos.card : ℝ≥0∞)⁻¹ • ∑ a : ASub, Measure.dirac (z_of a)
  have hm₀_prob : IsProbabilityMeasure m₀ := ⟨by
    have hcard : (Fintype.card ASub : ℝ≥0∞) = (A_pos.card : ℝ≥0∞) := by simp [ASub]
    have hne0 : (A_pos.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA_ne).ne'
    simp [m₀, hcard, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)]⟩
  let LStarIter (n : ℕ) : Measure X₀ :=
    ∑ w : Fin n → A,
      (m₀.restrict {z : X₀ | Dynamics.IsOneSidedPrefix T₀ n z w}).map (branchWordCons T₀ n w)
  have hLStar_finite (n : ℕ) : IsFiniteMeasure (LStarIter n) := ⟨by
    dsimp only [LStarIter]; rw [measure_finset_sum_apply]
    exact ENNReal.sum_lt_top.mpr fun w _ ↦ by
      rw [Measure.map_apply (continuous_branchWordCons T₀ n w).measurable MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  have hLStar_int (n : ℕ) (g : C(X₀, ℝ)) : ∫ z, g z ∂(LStarIter n) = ∫ z, (L₀)^[n] g z ∂m₀ := by
    have hind_eq (w : Fin n → A) (z : X₀) :
        Set.indicator {z : X₀ | Dynamics.IsOneSidedPrefix T₀ n z w} (g ∘ branchWordCons T₀ n w) z =
        if hw : Dynamics.IsOneSidedPrefix T₀ n z w then
          g (Dynamics.oneSidedPrefixCons w z hw) else 0 := by
      by_cases hw : Dynamics.IsOneSidedPrefix T₀ n z w
      · have hmem : z ∈ {z : X₀ | Dynamics.IsOneSidedPrefix T₀ n z w} := hw
        rw [Set.indicator_of_mem hmem, dite_eq_left hw]
        change g (branchWordCons T₀ n w z) = g (Dynamics.oneSidedPrefixCons w z hw)
        rw [branchWordCons_eq_oneSidedPrefixCons hw]
      · have hnmem : z ∉ {z : X₀ | Dynamics.IsOneSidedPrefix T₀ n z w} := hw
        rw [Set.indicator_of_notMem hnmem, dite_eq_right hw]
    dsimp only [LStarIter]
    rw [integral_finset_sum_meas _ _ (fun w _ ↦ ⟨by
      rw [Measure.map_apply (continuous_branchWordCons T₀ n w).measurable MeasurableSet.univ]
      exact measure_lt_top _ _⟩) g.continuous.measurable ⟨supBd g, hsupBd g⟩]
    have hterm (w : Fin n → A) :
        ∫ z, g z ∂((m₀.restrict {z : X₀ | Dynamics.IsOneSidedPrefix T₀ n z w}).map
          (branchWordCons T₀ n w)) =
        ∫ z, (if hw : Dynamics.IsOneSidedPrefix T₀ n z w then
          g (Dynamics.oneSidedPrefixCons w z hw) else 0) ∂m₀ := by
      rw [integral_map (continuous_branchWordCons T₀ n w).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
        ← MeasureTheory.integral_indicator (isClopen_sftPrefix T₀ n w).1.measurableSet]
      exact integral_congr_ae (.of_forall (hind_eq w))
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      integral_finset_sum_fun Finset.univ m₀ _ fun w _ ↦ ?_]
    · refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [L₀]; rw [Dynamics.sftTransferOp_iterate_eq_sum_prefixes]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : Dynamics.IsOneSidedPrefix T₀ n z w
      · rw [dite_eq_left hw, dite_eq_left hw, birkhoffSum]; simp
      · rw [dite_eq_right hw, dite_eq_right hw]
    · have _ := hm₀_prob
      refine Integrable.of_bound
        (((g.continuous.comp (continuous_branchWordCons T₀ n w)).measurable.indicator
          (isClopen_sftPrefix T₀ n w).1.measurableSet).aestronglyMeasurable.congr
          (.of_forall (hind_eq w)))
        (max (supBd g) 0) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]; split_ifs
      · exact (hsupBd g _).trans (le_max_left _ 0)
      · simp [le_max_right (supBd g) 0]
  have hLStar_step (n : ℕ) (g : C(X₀, ℝ)) :
      ∫ z, g z ∂(LStarIter (n + 1)) = ∫ z, L₀ g z ∂(LStarIter n) := by
    rw [hLStar_int (n + 1) g]
    exact (hLStar_int n ⟨L₀ g, continuous_sftTransferOp_zero T₀ g.continuous⟩).symm
  let a (n : ℕ) : ℝ := ∫ z, (L₀)^[n] (fun _ ↦ 1) z ∂m₀
  have ha_eq_univ (n : ℕ) : (LStarIter n Set.univ).toReal = a n := by
    have hL1 : (∫ z, (1 : C(X₀, ℝ)) z ∂(LStarIter n)) = (LStarIter n Set.univ).toReal := by
      simp [Measure.real]
    rw [← hL1, hLStar_int n 1]; rfl
  have ha_bounds (n : ℕ) :
      (A_pos.card : ℝ)⁻¹ ≤ a n ∧ a n ≤ Dynamics.sftPartitionSum T₀ 0 n ∧
      Dynamics.sftPartitionSum T₀ 0 n ≤ (A_pos.card : ℝ) * a n := by
    have hZ_bdd : BddAbove (Set.range fun z : X₀ ↦ (L₀)^[n] (fun _ ↦ 1) z) :=
      Dynamics.bddAbove_sftTransferOp_iterate_one (ψ := (0 : X₀ → ℝ)) (fun _ ↦ le_rfl) n
    have hnonneg (z : X₀) : 0 ≤ (L₀)^[n] (fun _ ↦ 1) z := by
      dsimp only [L₀]; rw [sftTransferOp_zero_iterate_one_eq_card]; positivity
    have ha_le : a n ≤ Dynamics.sftPartitionSum T₀ 0 n := by
      have h1 := integral_mono_of_nonneg (μ := m₀) (.of_forall hnonneg)
        (integrable_const (Dynamics.sftPartitionSum T₀ 0 n))
        (.of_forall fun z ↦ le_csSup hZ_bdd ⟨z, rfl⟩)
      rwa [integral_const, smul_eq_mul, Measure.real,
        @measure_univ _ _ m₀ hm₀_prob, ENNReal.toReal_one, one_mul] at h1
    have hcard_pos : (0 : ℝ) < A_pos.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
    have ha_sum : a n = (A_pos.card : ℝ)⁻¹ * ∑ b : ASub, (L₀)^[n] (fun _ ↦ 1) (z_of b) := by
      dsimp only [a, m₀]
      rw [integral_smul_measure,
        integral_finset_sum_meas Finset.univ (fun b : ASub ↦ Measure.dirac (z_of b))
          (fun _ _ ↦ inferInstance) (f := fun z ↦ (L₀)^[n] (fun _ ↦ 1) z)
          (Dynamics.measurable_sftTransferOp_iterate measurable_const measurable_const n)
          ⟨Dynamics.sftPartitionSum T₀ 0 n, fun z ↦ by
            rw [abs_of_nonneg (hnonneg z)]; exact le_csSup hZ_bdd ⟨z, rfl⟩⟩]
      simp [ENNReal.toReal_inv, integral_dirac]
    have hZ_le_sum : Dynamics.sftPartitionSum T₀ 0 n ≤
        ∑ b : ASub, (L₀)^[n] (fun _ ↦ 1) (z_of b) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      let bz : ASub := ⟨z.1 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, rfl⟩⟩⟩
      have heq_bz : (L₀)^[n] (fun _ ↦ 1) z = (L₀)^[n] (fun _ ↦ 1) (z_of bz) := by
        dsimp only [L₀]; rw [sftTransferOp_zero_iterate_one_eq_card,
          sftTransferOp_zero_iterate_one_eq_card]
        congr 2; ext w; cases n with
        | zero => simp [Dynamics.isOneSidedPrefix_iff]
        | succ m => simp [Dynamics.isOneSidedPrefix_iff, hz_of bz, bz]
      change (L₀)^[n] (fun _ ↦ 1) z ≤ _
      rw [heq_bz]; exact Finset.single_le_sum (fun b _ ↦ hnonneg (z_of b)) (Finset.mem_univ bz)
    refine ⟨?_, ha_le, ?_⟩
    · rw [ha_sum, inv_eq_one_div, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((sftPartitionSum_zero_bounds T₀ n).1.trans hZ_le_sum) hcard_pos.le
    · rw [ha_sum, mul_inv_cancel_left₀ hcard_pos.ne']; exact hZ_le_sum
  have ha_tendsto : Tendsto (fun n : ℕ ↦ Real.log (a n) / (n : ℝ)) atTop (𝓝 h₀) := by
    have hZ_tendsto := Dynamics.tendsto_log_sftPartitionSum_div
      (ψ := (0 : X₀ → ℝ)) (M := 0) (fun _ ↦ by simp)
    have hcard_pos : (0 : ℝ) < A_pos.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
    have hlow : Tendsto (fun n : ℕ ↦
        Real.log (Dynamics.sftPartitionSum T₀ 0 n) / (n : ℝ) -
          Real.log (A_pos.card : ℝ) / (n : ℝ)) atTop (𝓝 h₀) := by
      simpa using hZ_tendsto.sub ((tendsto_const_nhds (x := Real.log (A_pos.card : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hZ_tendsto
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    · have ha_pos : 0 < a n := lt_of_lt_of_le (inv_pos.mpr hcard_pos) (ha_bounds n).1
      have hlog := Real.log_le_log (lt_of_lt_of_le ha_pos (ha_bounds n).2.1) (ha_bounds n).2.2
      rw [Real.log_mul hcard_pos.ne' ha_pos.ne'] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      rw [add_div] at hdiv; linarith
    · have ha_pos : 0 < a n := lt_of_lt_of_le (inv_pos.mpr hcard_pos) (ha_bounds n).1
      exact div_le_div_of_nonneg_right
        (Real.log_le_log ha_pos (ha_bounds n).2.1) (Nat.cast_nonneg n)
  let lam_seq (k : ℕ) : ℝ := Real.exp (h₀ - 1 / (k + 1 : ℝ))
  have hlam_seq_pos (k : ℕ) : 0 < lam_seq k := Real.exp_pos _
  let b (k n : ℕ) : ℝ := (lam_seq k)⁻¹ ^ n * a n
  have hb_pos (k n : ℕ) : 0 < b k n :=
    mul_pos (pow_pos (inv_pos.mpr (hlam_seq_pos k)) n)
      (lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne))) (ha_bounds n).1)
  let S (k N : ℕ) : ℝ := ∑ n ∈ Finset.range N, b k n
  have hS_pos (k N : ℕ) (hN : 1 ≤ N) : 0 < S k N :=
    Finset.sum_pos (fun n _ ↦ hb_pos k n) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let err_bd (k : ℕ) : ℝ := 3 * (Real.exp (1 / (k + 1 : ℝ)) - 1)
  have hex_Nk : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ (b k N + 1) / S k N < err_bd k := by
    intro k
    let δ : ℝ := 1 / (k + 1 : ℝ); have hδ : 0 < δ := by positivity
    let c : ℝ := Real.exp δ - 1; have hc : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)
    have hlogb : Tendsto (fun n : ℕ ↦ Real.log (b k n) / (n : ℝ)) atTop (𝓝 δ) := by
      have hrew : Tendsto (fun n : ℕ ↦ Real.log (a n) / (n : ℝ) - (h₀ - δ))
          atTop (𝓝 (h₀ - (h₀ - δ))) := ha_tendsto.sub tendsto_const_nhds
      rw [sub_sub_cancel] at hrew
      refine hrew.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha_pos : 0 < a n :=
        lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne))) (ha_bounds n).1
      dsimp only [b, lam_seq]
      rw [Real.log_mul (pow_ne_zero n (inv_ne_zero (Real.exp_ne_zero _))) ha_pos.ne',
        Real.log_pow, Real.log_inv, Real.log_exp, add_div, mul_div_cancel_left₀ _ hn0]; ring
    have hb_top : Tendsto (fun n : ℕ ↦ b k n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (show 0 < δ / 2 by positivity) tendsto_natCast_atTop_atTop))
      filter_upwards [hlogb.eventually (eventually_ge_nhds (by linarith : δ / 2 < δ)),
        eventually_ge_atTop 1] with n hn hn1
      dsimp only [Function.comp_apply]
      calc Real.exp ((δ / 2) * (n : ℝ)) ≤ Real.exp (Real.log (b k n)) :=
            Real.exp_le_exp.mpr ((le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp hn)
        _ = b k n := Real.exp_log (hb_pos k n)
    have hS_top : Tendsto (fun N : ℕ ↦ S k N) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro M
      obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hb_top 1
      obtain ⟨K, hK⟩ := exists_nat_gt M
      refine ⟨N₀ + K, fun N hN ↦ ?_⟩
      have hsub : Finset.Ico N₀ (N₀ + K) ⊆ Finset.range N := fun x hx ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hx).2; omega)
      calc M ≤ (K : ℝ) := hK.le
        _ = ∑ _ ∈ Finset.Ico N₀ (N₀ + K), (1 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico N₀ (N₀ + K), b k n :=
            Finset.sum_le_sum fun n hn ↦ hN₀ n (Finset.mem_Ico.mp hn).1
        _ ≤ S k N := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ (hb_pos k n).le
    by_contra hno; push Not at hno
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hS_top (1 / c)
    have hb_step (m : ℕ) : (2 * c) * S k (N₀ + 1 + m) ≤ b k (N₀ + 1 + m) := by
      have hmul := (le_div_iff₀ (hS_pos k _ (by omega))).mp (hno (N₀ + 1 + m) (by omega))
      have h1le : 1 ≤ S k (N₀ + 1 + m) * c := (div_le_iff₀ hc).mp (hN₀ (N₀ + 1 + m) (by omega))
      linarith
    have hS_grow (m : ℕ) : (1 + 2 * c) ^ m * S k (N₀ + 1) ≤ S k (N₀ + 1 + m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := hb_step m
        rw [show N₀ + 1 + (m + 1) = (N₀ + 1 + m) + 1 by omega,
          show S k ((N₀ + 1 + m) + 1) = S k (N₀ + 1 + m) + b k (N₀ + 1 + m) by
            simp [S, Finset.sum_range_succ]]
        calc (1 + 2 * c) ^ (m + 1) * S k (N₀ + 1)
            = (1 + 2 * c) * ((1 + 2 * c) ^ m * S k (N₀ + 1)) := by rw [pow_succ']; ring
          _ ≤ (1 + 2 * c) * S k (N₀ + 1 + m) := mul_le_mul_of_nonneg_left ih (by positivity)
          _ ≤ S k (N₀ + 1 + m) + b k (N₀ + 1 + m) := by linarith
    have hlt_log : δ < Real.log (1 + 2 * c) := by
      rw [← Real.log_exp δ]; exact Real.log_lt_log (Real.exp_pos δ) (by dsimp [c]; linarith)
    have hc_pos : 0 < 2 * c * S k (N₀ + 1) :=
      mul_pos (by positivity) (hS_pos k (N₀ + 1) (by omega))
    have ht1 : Tendsto (fun m : ℕ ↦
        Real.log (2 * c * S k (N₀ + 1)) / ((N₀ + 1 + m : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := Real.log (2 * c * S k (N₀ + 1)))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1)))).congr fun m ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    have ht2 : Tendsto (fun m : ℕ ↦
        ((m : ℝ) / ((N₀ + 1 + m : ℕ) : ℝ)) * Real.log (1 + 2 * c)) atTop
        (𝓝 (1 * Real.log (1 + 2 * c))) := by
      refine Tendsto.mul ?_ tendsto_const_nhds
      have h1 : Tendsto (fun m : ℕ ↦ 1 - (N₀ + 1 : ℝ) / ((m + (N₀ + 1) : ℕ) : ℝ))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (N₀ + 1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1))))
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
      have hm0 : ((N₀ + 1 + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcomm : ((m + (N₀ + 1) : ℕ) : ℝ) = ((N₀ + 1 + m : ℕ) : ℝ) := by push_cast; ring
      rw [hcomm]; push_cast; field_simp [hm0]; ring
    have hsum_lim := ht1.add ht2; rw [zero_add, one_mul] at hsum_lim
    have hmid_lt2 : (δ + Real.log (1 + 2 * c)) / 2 < Real.log (1 + 2 * c) := by linarith
    have hlogb_ge : ∀ᶠ m in atTop, (δ + Real.log (1 + 2 * c)) / 2 ≤
        Real.log (b k (N₀ + 1 + m)) / ((N₀ + 1 + m : ℕ) : ℝ) := by
      filter_upwards [hsum_lim.eventually (eventually_ge_nhds hmid_lt2)] with m hm
      have h1c_pos : 0 < 1 + 2 * c := by positivity
      have hle_b : (2 * c * S k (N₀ + 1)) * (1 + 2 * c) ^ m ≤ b k (N₀ + 1 + m) := by
        have h1 := mul_le_mul_of_nonneg_left (hS_grow m) (show 0 ≤ 2 * c by positivity)
        have h2 := hb_step m; linarith [show (2 * c * S k (N₀ + 1)) * (1 + 2 * c) ^ m =
          2 * c * ((1 + 2 * c) ^ m * S k (N₀ + 1)) by ring]
      have hlg := Real.log_le_log (mul_pos hc_pos (pow_pos h1c_pos m)) hle_b
      rw [Real.log_mul hc_pos.ne' (pow_ne_zero m h1c_pos.ne'), Real.log_pow] at hlg
      have hdiv := div_le_div_of_nonneg_right hlg (Nat.cast_nonneg (N₀ + 1 + m))
      rw [add_div, mul_div_right_comm] at hdiv; linarith
    have hlogb_le : ∀ᶠ m in atTop,
        Real.log (b k (N₀ + 1 + m)) / ((N₀ + 1 + m : ℕ) : ℝ) <
          (δ + Real.log (1 + 2 * c)) / 2 :=
      ((hlogb.comp (tendsto_add_atTop_nat (N₀ + 1))).congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm m (N₀ + 1)]).eventually
        (eventually_lt_nhds (by linarith))
    obtain ⟨m, hm1, hm2⟩ := (hlogb_ge.and hlogb_le).exists; linarith
  choose N_seq hN_pos hN_small using hex_Nk
  let μ_seq (k : ℕ) : Measure X₀ :=
    ENNReal.ofReal (S k (N_seq k))⁻¹ •
      ∑ n ∈ Finset.range (N_seq k), ENNReal.ofReal ((lam_seq k)⁻¹ ^ n) • LStarIter n
  have hμ_prob (k : ℕ) : IsProbabilityMeasure (μ_seq k) := ⟨by
    have hSk_pos := hS_pos k (N_seq k) (hN_pos k)
    dsimp only [μ_seq]; rw [smul_apply, measure_finset_sum_apply, smul_eq_mul]
    have hterm (n : ℕ) : (ENNReal.ofReal ((lam_seq k)⁻¹ ^ n) • LStarIter n) Set.univ =
        ENNReal.ofReal (b k n) := by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ha_eq_univ n,
        ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (hlam_seq_pos k).le) n)]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n,
      ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ (hb_pos k n).le)]
    change ENNReal.ofReal (S k (N_seq k))⁻¹ * ENNReal.ofReal (S k (N_seq k)) = 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hSk_pos.le), inv_mul_cancel₀ hSk_pos.ne',
      ENNReal.ofReal_one]⟩
  have hμ_int (k : ℕ) (g : C(X₀, ℝ)) :
      ∫ z, g z ∂(μ_seq k) = (S k (N_seq k))⁻¹ * ∑ n ∈ Finset.range (N_seq k),
        (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n) := by
    have hSk_pos := hS_pos k (N_seq k) (hN_pos k)
    dsimp only [μ_seq]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hSk_pos.le), smul_eq_mul]
    congr 1
    rw [integral_finset_sum_meas (Finset.range (N_seq k)) _
      (fun n _ ↦ @Measure.smul_finite _ _ _ (hLStar_finite n) _ ENNReal.ofReal_ne_top)
      g.continuous.measurable ⟨supBd g, hsupBd g⟩]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal
      (pow_nonneg (inv_nonneg.mpr (hlam_seq_pos k).le) n), smul_eq_mul]
  have hμ_eig_err (k : ℕ) (g : C(X₀, ℝ)) :
      |∫ z, L₀ g z ∂(μ_seq k) - lam_seq k * ∫ z, g z ∂(μ_seq k)| ≤
        lam_seq k * max (supBd g) 0 * err_bd k := by
    let Lg : C(X₀, ℝ) := ⟨L₀ g, continuous_sftTransferOp_zero T₀ g.continuous⟩
    change |∫ z, Lg z ∂(μ_seq k) - lam_seq k * ∫ z, g z ∂(μ_seq k)| ≤ _
    rw [hμ_int k Lg, hμ_int k g]
    have hSk_pos := hS_pos k (N_seq k) (hN_pos k); have hl0 := (hlam_seq_pos k).ne'
    have hsum_eq :
        (∑ n ∈ Finset.range (N_seq k), (lam_seq k)⁻¹ ^ n * ∫ z, Lg z ∂(LStarIter n)) =
        ∑ n ∈ Finset.range (N_seq k), (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter (n + 1)) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hLStar_step n g]; rfl
    have htel : ∀ N : ℕ, 1 ≤ N →
        (∑ n ∈ Finset.range N, (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter (n + 1))) -
          lam_seq k * (∑ n ∈ Finset.range N, (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n)) =
        lam_seq k * ((lam_seq k)⁻¹ ^ N * ∫ z, g z ∂(LStarIter N) -
          ∫ z, g z ∂(LStarIter 0)) := by
      intro N hN; induction N with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.zero_add, pow_one]
                  field_simp [hl0]
        | succ r =>
          have hih := ih (by omega)
          rw [Finset.sum_range_succ (fun n ↦ (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter (n + 1))),
            Finset.sum_range_succ (fun n ↦ (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n))]
          have hstep_rew :
              ((∑ n ∈ Finset.range (r + 1),
                  (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter (n + 1))) +
                (lam_seq k)⁻¹ ^ (r + 1) * ∫ z, g z ∂(LStarIter (r + 1 + 1))) -
              lam_seq k * ((∑ n ∈ Finset.range (r + 1),
                  (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n)) +
                (lam_seq k)⁻¹ ^ (r + 1) * ∫ z, g z ∂(LStarIter (r + 1))) =
              ((∑ n ∈ Finset.range (r + 1),
                  (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter (n + 1))) -
                lam_seq k * ∑ n ∈ Finset.range (r + 1),
                  (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n)) +
              ((lam_seq k)⁻¹ ^ (r + 1) * ∫ z, g z ∂(LStarIter (r + 1 + 1)) -
                lam_seq k * ((lam_seq k)⁻¹ ^ (r + 1) * ∫ z, g z ∂(LStarIter (r + 1)))) := by ring
          rw [hstep_rew, hih]
          have hpow1 : lam_seq k * (lam_seq k)⁻¹ ^ (r + 1 + 1) = (lam_seq k)⁻¹ ^ (r + 1) := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
          rw [mul_sub, mul_sub, ← mul_assoc (lam_seq k) ((lam_seq k)⁻¹ ^ (r + 1 + 1)), hpow1]
          ring
    have hrew : (S k (N_seq k))⁻¹ *
          (∑ n ∈ Finset.range (N_seq k), (lam_seq k)⁻¹ ^ n * ∫ z, Lg z ∂(LStarIter n)) -
        lam_seq k * ((S k (N_seq k))⁻¹ *
          ∑ n ∈ Finset.range (N_seq k), (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n)) =
        (S k (N_seq k))⁻¹ *
          ((∑ n ∈ Finset.range (N_seq k), (lam_seq k)⁻¹ ^ n * ∫ z, Lg z ∂(LStarIter n)) -
           lam_seq k * (∑ n ∈ Finset.range (N_seq k),
             (lam_seq k)⁻¹ ^ n * ∫ z, g z ∂(LStarIter n))) := by ring
    rw [hrew, hsum_eq, htel (N_seq k) (hN_pos k), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hSk_pos.le), abs_mul, abs_of_nonneg (hlam_seq_pos k).le]
    let M' := max (supBd g) 0
    have hint_bd (n : ℕ) : |∫ z, g z ∂(LStarIter n)| ≤ M' * a n := by
      have hfin := hLStar_finite n
      calc |∫ z, g z ∂(LStarIter n)| ≤ ∫ z, |g z| ∂(LStarIter n) := abs_integral_le_integral_abs
        _ ≤ ∫ _z : X₀, M' ∂(LStarIter n) := integral_mono_of_nonneg
            (.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const M') (.of_forall fun z ↦ (hsupBd g z).trans (le_max_left _ 0))
        _ = M' * a n := by rw [integral_const, smul_eq_mul, Measure.real, ha_eq_univ n, mul_comm]
    have ha0 : a 0 = 1 := by simp [a]
    have hnum_bd : |(lam_seq k)⁻¹ ^ (N_seq k) * ∫ z, g z ∂(LStarIter (N_seq k)) -
        ∫ z, g z ∂(LStarIter 0)| ≤ M' * (b k (N_seq k) + 1) := by
      have h1 : |(lam_seq k)⁻¹ ^ (N_seq k) * ∫ z, g z ∂(LStarIter (N_seq k)) -
          ∫ z, g z ∂(LStarIter 0)| ≤
          (lam_seq k)⁻¹ ^ (N_seq k) * (M' * a (N_seq k)) + M' * a 0 := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hint_bd 0))
        rw [abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (hlam_seq_pos k).le) (N_seq k))]
        exact mul_le_mul_of_nonneg_left (hint_bd (N_seq k)) (by positivity)
      calc |(lam_seq k)⁻¹ ^ (N_seq k) * ∫ z, g z ∂(LStarIter (N_seq k)) -
            ∫ z, g z ∂(LStarIter 0)|
          ≤ (lam_seq k)⁻¹ ^ (N_seq k) * (M' * a (N_seq k)) + M' * a 0 := h1
        _ = M' * (b k (N_seq k) + 1) := by dsimp only [b]; rw [ha0]; ring
    calc (S k (N_seq k))⁻¹ * (lam_seq k *
          |(lam_seq k)⁻¹ ^ (N_seq k) * ∫ z, g z ∂(LStarIter (N_seq k)) -
            ∫ z, g z ∂(LStarIter 0)|)
        ≤ (S k (N_seq k))⁻¹ * (lam_seq k * (M' * (b k (N_seq k) + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnum_bd (hlam_seq_pos k).le) (inv_nonneg.mpr hSk_pos.le)
      _ = lam_seq k * M' * ((b k (N_seq k) + 1) / S k (N_seq k)) := by rw [div_eq_inv_mul]; ring
      _ ≤ lam_seq k * M' * err_bd k :=
          mul_le_mul_of_nonneg_left (hN_small k).le
            (mul_nonneg (hlam_seq_pos k).le (le_max_right _ 0))
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X₀, ℝ)
  have hD_ne : D.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, dense_iff_closure_eq, closure_empty] at hD_dense; exact Set.empty_ne_univ hD_dense
  obtain ⟨e, he_surj⟩ := hD_count.exists_eq_range hD_ne
  obtain ⟨r, hr_mono, hr_conv⟩ := exists_diagonal_subseq_convergent
    (fun m k ↦ ∫ z, e m z ∂(μ_seq k)) (fun m ↦ supBd (e m)) fun m k ↦ by
      have _ := hμ_prob k; rw [Set.mem_Icc, ← abs_le]
      calc |∫ z, e m z ∂(μ_seq k)| ≤ ∫ z, |e m z| ∂(μ_seq k) := abs_integral_le_integral_abs
        _ ≤ ∫ _z : X₀, supBd (e m) ∂(μ_seq k) := integral_mono_of_nonneg
            (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) (.of_forall (hsupBd (e m)))
        _ = supBd (e m) := by simp
  have hall_conv : ∀ g : C(X₀, ℝ),
      ∃ l : ℝ, Tendsto (fun k ↦ ∫ z, g z ∂(μ_seq (r k))) atTop (𝓝 l) :=
    exists_tendsto_of_dense_approx (fun k g ↦ ∫ z, g z ∂(μ_seq (r k)))
      (fun k g d ↦ by
        have _ := hμ_prob (r k)
        rw [← integral_sub
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
          (d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace d))]
        calc |∫ z, (g z - d z) ∂(μ_seq (r k))|
            ≤ ∫ z, |g z - d z| ∂(μ_seq (r k)) := abs_integral_le_integral_abs
          _ ≤ ∫ _z : X₀, dist g d ∂(μ_seq (r k)) :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (.of_forall fun z ↦ by
                  simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := d) z)
          _ = dist g d := by simp)
      hD_dense (fun d hdD ↦ by rw [he_surj] at hdD; obtain ⟨m, rfl⟩ := hdD; exact hr_conv m)
  let L : C(X₀, ℝ) → ℝ := fun g ↦ limUnder atTop (fun k ↦ ∫ z, g z ∂(μ_seq (r k)))
  have hL : ∀ g : C(X₀, ℝ), Tendsto (fun k ↦ ∫ z, g z ∂(μ_seq (r k))) atTop (𝓝 (L g)) :=
    fun g ↦ tendsto_nhds_limUnder (hall_conv g)
  obtain ⟨μ, hμ_rep⟩ := exists_probMeasure_of_continuousMap_limit L
    (fun g₁ g₂ ↦ tendsto_nhds_unique (hL (g₁ + g₂)) (((hL g₁).add (hL g₂)).congr fun k ↦ by
      have _ := hμ_prob (r k)
      exact (integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g₂))).symm))
    (fun c g ↦ tendsto_nhds_unique (hL (c • g))
      (((hL g).const_mul c).congr fun k ↦ (integral_smul c g).symm))
    (fun g₁ g₂ hle ↦ le_of_tendsto_of_tendsto' (hL g₁) (hL g₂) fun k ↦ by
      have _ := hμ_prob (r k)
      exact integral_mono
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₁))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g₂)) hle)
    (tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr fun k ↦ by
      have _ := hμ_prob (r k); simp))
  refine ⟨μ, fun g hg ↦ ?_⟩
  let gC : C(X₀, ℝ) := ⟨g, hg⟩; let LgC : C(X₀, ℝ) := ⟨L₀ g, continuous_sftTransferOp_zero T₀ hg⟩
  have hinv_tendsto : Tendsto (fun k ↦ 1 / ((r k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.comp hr_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hlam_tendsto : Tendsto (fun k ↦ lam_seq (r k)) atTop (𝓝 lam) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub hinv_tendsto)
  have herr_tendsto : Tendsto (fun k ↦ err_bd (r k)) atTop (𝓝 0) := by
    simpa [err_bd] using (tendsto_const_nhds (x := (3 : ℝ))).mul
      ((Real.continuous_exp.continuousAt.tendsto.comp hinv_tendsto).sub
        (tendsto_const_nhds (x := (1 : ℝ))))
  have hzero : Tendsto (fun k ↦
      ∫ z, L₀ g z ∂(μ_seq (r k)) - lam_seq (r k) * ∫ z, g z ∂(μ_seq (r k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ lam_seq (r k) * max (supBd gC) 0 * err_bd (r k))
      (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; exact hμ_eig_err (r k) gC
    · simpa using (hlam_tendsto.mul_const (max (supBd gC) 0)).mul herr_tendsto
  have heq0 : L LgC - lam * L gC = 0 :=
    tendsto_nhds_unique ((hL LgC).sub (hlam_tendsto.mul (hL gC))) hzero
  change Real.exp h₀ * ∫ z, gC z ∂(μ : Measure X₀) = ∫ z, LgC z ∂(μ : Measure X₀)
  rw [hμ_rep gC, hμ_rep LgC]; dsimp only [lam] at heq0; linarith


end ZeroPotentialEigenmeasure

end Papers.arxiv_2501_10932
