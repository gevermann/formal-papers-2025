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

public import Papers.arxiv_2501_10932.MainTheorems

/-!
# Supplementary Topological Properties, Source-Errata Counterexamples, and Non-Vacuity
(`arXiv:2501.10932`)

Formalizes the remaining auxiliary topological statements from Section 1.2 and Section 2.1.1 of
Leplaideur (`arXiv:2501.10932`), concrete genuine-carrier counterexamples for the two Case-1 source
statement discrepancies documented in `README.md#formalization-notes`, and a joint positive-entropy
non-vacuity
witness for `theoA`, `theoB_real`, and `theoA_coboundary`:
- `upperSemicontinuous_manePotential_fst`: upper semicontinuity of $x \mapsto S(x, y)$
  (`main.tex`, line 295).
- `disjoint_irreducibleComponents` and `exists_pos_dist_irreducibleComponents`: pairwise
  disjointness and positive separation distance between distinct irreducible components
  (`main.tex`, line 323).
- `manePotential_ge_of_tendsto_nhds`: topological-convergence formulation of Lemma `lem-techmane`
  (`main.tex`, lines 426–430).
- `counterexample_lem_finitcosts3`: primitive full 2-shift golden-mean counterexample showing that
  the literal finiteness claims in `lem-finitcosts3` (`main.tex:597`) and `main.tex:1120` fail
  when a point of $\Omega_i$ lacks a 1-step preimage outside $\Omega_i$.
- `counterexample_lemaManebon_item2`: counterexample on the same primitive shift showing that
  `lemaManebon` item 2 (`main.tex:472`, `main.tex:294`) fails when $x \notin \Omega$ ($y \mapsto
  S(x, y)$ is neither real-valued nor continuous).
- `nonvacuity_theoA_and_theoB_real` and `nonvacuity_theoA_coboundary`: joint inhabitation of all
  hypotheses of `theoA`, `theoB_real`, and `theoA_coboundary` on a primitive shift with
  positive ground-state entropy $h = \log 2 > 0$.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section AuxiliaryTopologicalProperties

variable {ι : Type*}

/-- Upper semicontinuity of $x \mapsto S(x, y)$ in `WithBot ℝ` (Section 1.2, line 295):
for any $x, y \in X$ and $c \in \mathbb{R}$ with $S(x, y) < c$, there exists $\varepsilon > 0$
such that $S(x', y) < c$ whenever $d(x, x') < \varepsilon$. -/
theorem upperSemicontinuous_manePotential_fst {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA_nonpos : ∀ x, A x ≤ 0)
    (x y : Dynamics.OneSidedMarkovSpace T) {c : ℝ}
    (hc : manePotential T A x y < (c : WithBot ℝ)) :
    ∃ ε > 0, ∀ x' : Dynamics.OneSidedMarkovSpace T,
      sftDist x x' < ε → manePotential T A x' y < (c : WithBot ℝ) := by
  rw [manePotential_def] at hc
  have hlt_eps : ∃ ε : ℝ, 0 < ε ∧ manePotentialEps T A ε x y < (c : WithBot ℝ) := by
    by_contra! hall
    have hc_le : (c : WithBot ℝ) ≤
        ⨅ (ε : ℝ) (_ : 0 < ε), manePotentialEps T A ε x y := by
      refine le_ciInf fun ε ↦ ?_
      by_cases hε : 0 < ε
      · rw [ciInf_pos hε]; exact hall ε hε
      · have hle0 : (c : WithBot ℝ) ≤ (0 : WithBot ℝ) := by
          by_contra! hpos
          have hc_pos : 0 < c := WithBot.coe_lt_coe.mp hpos
          have hfalse := (hall 1 zero_lt_one).trans_lt
            ((manePotentialEps_nonpos hA_nonpos 1 x y).trans_lt
              (WithBot.coe_lt_coe.mpr hc_pos))
          exact lt_irrefl _ hfalse
        rw [iInf, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hε h⟩,
          WithBot.sInf_eq (by simp) (by simp)]
        simpa using hle0
    exact (hc.trans_le hc_le).false
  obtain ⟨ε, hε, hlt⟩ := hlt_eps
  refine ⟨ε / 2, half_pos hε, fun x' hx' ↦ ?_⟩
  refine (manePotential_le_manePotentialEps T A (half_pos hε) x' y).trans_lt ?_
  have hmono : manePotentialEps T A (ε / 2) x' y ≤ manePotentialEps T A ε x y := by
    rw [manePotentialEps_def, manePotentialEps_def]
    refine ciSup_le' fun n ↦ ciSup_le' fun hn ↦ ciSup_le' fun z ↦
      ciSup_le' fun hz ↦ ciSup_le' fun hdist ↦ ?_
    have hxz : sftDist x z < ε :=
      (sftDist_triangle x x' z).trans_lt (by linarith)
    exact birkhoffSum_le_manePotentialEps hA_nonpos hn hz hxz
  exact hmono.trans_lt hlt

/-- Distinct irreducible components of $\Omega$ are disjoint. -/
theorem disjoint_irreducibleComponents {T : ι → ι → Prop}
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C₁ C₂ : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC₁ : IsIrreducibleComponent T A C₁) (hC₂ : IsIrreducibleComponent T A C₂)
    (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  obtain ⟨x₁, _, rfl⟩ := hC₁
  obtain ⟨x₂, _, rfl⟩ := hC₂
  ext w
  exact ⟨fun h₁ ↦ aubryRel_trans hA hA_nonpos hz₂
      (aubryRel_trans hA hA_nonpos (aubryRel_symm hz₁) h₁),
    fun h₂ ↦ aubryRel_trans hA hA_nonpos hz₁
      (aubryRel_trans hA hA_nonpos (aubryRel_symm hz₂) h₂)⟩

/-- Distinct irreducible components are at positive `sftDist` distance from each other
(Section 1.2, line 323). -/
theorem exists_pos_dist_irreducibleComponents [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C₁ C₂ : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC₁ : IsIrreducibleComponent T A C₁) (hC₂ : IsIrreducibleComponent T A C₂)
    (hne : C₁ ≠ C₂) :
    ∃ δ > 0, ∀ x ∈ C₁, ∀ y ∈ C₂, δ ≤ sftDist x y := by
  have hK₁ := isClosed_irreducibleComponent hprim hA hA_nonpos hC₁
  have hK₂ := isClosed_irreducibleComponent hprim hA hA_nonpos hC₂
  have hdisj := disjoint_irreducibleComponents hA hA_nonpos hC₁ hC₂ hne
  have hcompact₁ : IsCompact C₁ := hK₁.isCompact
  have hcompact₂ : IsCompact C₂ := hK₂.isCompact
  rcases C₁.eq_empty_or_nonempty with rfl | hne₁
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  rcases C₂.eq_empty_or_nonempty with rfl | hne₂
  · exact ⟨1, zero_lt_one, fun _ _ _ h ↦ h.elim⟩
  have hagree_nhds (z : Dynamics.OneSidedMarkovSpace T) (N : ℕ) :
      ∀ᶠ z' in 𝓝 z, Dynamics.OneSidedAgreesUpTo N z z' := by
    have hall : ∀ᶠ z' in 𝓝 z, ∀ k ∈ Finset.range N, z.1 k = z'.1 k :=
      (eventually_all_finset (Finset.range N)).mpr fun k _ ↦ by
        have hcont : Continuous (fun w : Dynamics.OneSidedMarkovSpace T ↦ w.1 k) :=
          (continuous_apply k).comp continuous_subtype_val
        have hmem : (fun w : Dynamics.OneSidedMarkovSpace T ↦ w.1 k) ⁻¹' {z.1 k} ∈ 𝓝 z :=
          ((isOpen_discrete {z.1 k}).preimage hcont).mem_nhds rfl
        exact Filter.Eventually.mono hmem fun _ h ↦ (Set.mem_singleton_iff.mp h).symm
    exact hall.mono fun z' hz' ↦
      Dynamics.oneSidedAgreesUpTo_iff.mpr fun k hk ↦ hz' k (Finset.mem_range.mpr hk)
  have hcont_dist : Continuous
      (fun p : Dynamics.OneSidedMarkovSpace T × Dynamics.OneSidedMarkovSpace T ↦
        sftDist p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_two_zpow_lt (half_pos hε)
    have h1 : ∀ᶠ q : Dynamics.OneSidedMarkovSpace T × Dynamics.OneSidedMarkovSpace T in 𝓝 p,
        Dynamics.OneSidedAgreesUpTo N p.1 q.1 :=
      continuous_fst.continuousAt.eventually (hagree_nhds p.1 N)
    have h2 : ∀ᶠ q : Dynamics.OneSidedMarkovSpace T × Dynamics.OneSidedMarkovSpace T in 𝓝 p,
        Dynamics.OneSidedAgreesUpTo N p.2 q.2 :=
      continuous_snd.continuousAt.eventually (hagree_nhds p.2 N)
    filter_upwards [h1, h2] with q hq1 hq2
    have hd1 : sftDist p.1 q.1 < ε / 2 := (sftDist_le_pow_iff.mpr hq1).trans_lt hN
    have hd2 : sftDist p.2 q.2 < ε / 2 := (sftDist_le_pow_iff.mpr hq2).trans_lt hN
    have hub : sftDist q.1 q.2 - sftDist p.1 p.2 ≤ sftDist p.1 q.1 + sftDist p.2 q.2 := by
      have htri := (sftDist_triangle q.1 p.1 q.2).trans
        (add_le_add_right (sftDist_triangle p.1 p.2 q.2) _)
      rw [sftDist_symm q.1 p.1] at htri
      linarith
    have hlb : sftDist p.1 p.2 - sftDist q.1 q.2 ≤ sftDist p.1 q.1 + sftDist p.2 q.2 := by
      have htri := (sftDist_triangle p.1 q.1 p.2).trans
        (add_le_add_right (sftDist_triangle q.1 q.2 p.2) _)
      rw [sftDist_symm q.2 p.2] at htri
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
    (hcompact₁.prod hcompact₂).exists_isMinOn (hne₁.prod hne₂) hcont_dist.continuousOn
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  refine ⟨sftDist x₀ y₀, sftDist_pos_iff.mpr hxy_ne, fun x hx y hy ↦ hmin (Set.mk_mem_prod hx hy)⟩

/-- Topological-convergence formulation of **Lemma `lem-techmane`** (`main.tex:426–430`):
if $\overline{\xi}_n \to x$ in the product topology and $k_n \to +\infty$ with
$\sigma^{k_n}(\overline{\xi}_n) = y$ eventually, then any
$L \le \limsup_n S_{k_n}(A)(\overline{\xi}_n)$ satisfies $L \le S(x, y)$. -/
theorem manePotential_ge_of_tendsto_nhds [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ} (hA : ∀ x, A x ≤ 0)
    {x y : Dynamics.OneSidedMarkovSpace T}
    {ξ : ℕ → Dynamics.OneSidedMarkovSpace T} {k : ℕ → ℕ}
    (hξ : Tendsto ξ atTop (𝓝 x))
    (hk : Tendsto k atTop atTop)
    (hshift : ∀ᶠ n in atTop, (Dynamics.oneSidedMarkovShift T)^[k n] (ξ n) = y)
    {L : ℝ}
    (hL : ∀ δ : ℝ, 0 < δ →
      ∃ᶠ n in atTop, L - δ ≤ birkhoffSum (Dynamics.oneSidedMarkovShift T) A (k n) (ξ n)) :
    (L : WithBot ℝ) ≤ manePotential T A x y :=
  manePotential_ge_of_frequently hA (tendsto_sftDist_zero_of_tendsto hξ)
    (hk.eventually (eventually_ge_atTop 1)) hshift hL

end AuxiliaryTopologicalProperties

section SharedSymbolicHelpers

private lemma isOneSidedHolder_of_coord_bounded {ι : Type*}
    {T : ι → ι → Prop} (f : Dynamics.OneSidedMarkovSpace T → ℝ) (k : ℕ) (B : ℝ) (hB_nn : 0 ≤ B)
    (hbd : ∀ x, |f x| ≤ B)
    (hloc : ∀ x y : Dynamics.OneSidedMarkovSpace T, Dynamics.OneSidedAgreesUpTo k x y → f x = f y) :
    Dynamics.IsOneSidedHolder (1 / 2) f := by
  rw [Dynamics.isOneSidedHolder_iff]
  refine ⟨by norm_num, ⟨B, by rintro _ ⟨x, rfl⟩; exact hbd x⟩, ⟨2 * B * (2 : ℝ) ^ k, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n), Dynamics.oneSidedVar_def]
  refine Real.sSup_le (fun _ ⟨x, y, hagree, hr⟩ ↦ ?_)
    (mul_nonneg (by positivity) (pow_nonneg (by norm_num) n))
  rw [hr]
  by_cases hkn : k ≤ n
  · have hxy : Dynamics.OneSidedAgreesUpTo k x y := fun j hj ↦ hagree j (lt_of_lt_of_le hj hkn)
    rw [hloc x y hxy, sub_self, abs_zero]
    positivity
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    have hdiff : |f x - f y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hbd x, hbd y])
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnk.le
      calc (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) n)
    calc |f x - f y| ≤ 2 * B := hdiff
      _ = (2 * B) * 1 := by ring
      _ ≤ (2 * B) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * B * (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n := by ring

private lemma maxErgodicAverage_eq_zero_of_nonpos_of_fixed {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA_nonpos : ∀ x, A x ≤ 0) (hA_bd : ∃ B : ℝ, ∀ x, |A x| ≤ B)
    (x₀ : Dynamics.OneSidedMarkovSpace T)
    (hx₀_fix : Dynamics.oneSidedMarkovShift T x₀ = x₀)
    (hx₀_zero : A x₀ = 0) :
    Dynamics.maxErgodicAverage T A = 0 := by
  have : Nonempty (Dynamics.OneSidedMarkovSpace T) := ⟨x₀⟩
  obtain ⟨B, hB⟩ := hA_bd
  have hle : Dynamics.maxErgodicAverage T A ≤ 0 := by
    rw [← Dynamics.maxErgodicAverage_zero T]
    exact Dynamics.maxErgodicAverage_mono hB (M₂ := 0) (fun _ ↦ by simp) hA_nonpos
  have hit_fixed : ∀ k : ℕ, (Dynamics.oneSidedMarkovShift T)^[k] x₀ = x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, hx₀_fix, ih]
  have hge : 0 ≤ Dynamics.maxErgodicAverage T A := by
    have ht_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ Dynamics.sftTopologicalPressure T (t • A) := by
      intro t _
      have hn_ge (n : ℕ) (hn : 1 ≤ n) :
          (1 : ℝ) ≤ Dynamics.sftPartitionSum T (t • A) n := by
        let w : Fin n → ι := fun j ↦ x₀.1 j.1
        have hw : Dynamics.IsOneSidedPrefix T n x₀ w := by
          rw [Dynamics.isOneSidedPrefix_iff]
          refine ⟨fun k _ ↦ x₀.2 k, fun _ ↦ ?_⟩
          have h0 : x₀.1 0 = x₀.1 n := by
            rw [← zero_add n, ← Dynamics.oneSidedMarkovShift_iterate_val_apply T n x₀ 0,
              hit_fixed n]
          have hst := x₀.2 (n - 1)
          rwa [show n - 1 + 1 = n by omega, ← h0] at hst
        have hcons : Dynamics.oneSidedPrefixCons w x₀ hw = x₀ := by
          ext j
          by_cases hj : j < n
          · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hj]
          · have hge : n ≤ j := Nat.not_lt.mp hj
            rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge]
            have hconst : ∀ m : ℕ, x₀.1 m = x₀.1 0 := fun m ↦ by
              rw [← zero_add m, ← Dynamics.oneSidedMarkovShift_iterate_val_apply T m x₀ 0,
                hit_fixed m]
            rw [hconst j, hconst (j - n)]
        have hbirk : birkhoffSum (Dynamics.oneSidedMarkovShift T) (t • A) n x₀ = 0 := by
          rw [birkhoffSum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [hit_fixed k, hx₀_zero]
        have h1 := Dynamics.exp_birkhoffSum_mul_le_sftTransferOp_iterate
          (T := T) (ψ := t • A) (φ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) n x₀
        rw [hbirk, hit_fixed n, Real.exp_zero, mul_one] at h1
        have hbdd := Dynamics.bddAbove_sftTransferOp_iterate_one (T := T) (ψ := t • A)
          (M := t * B) (fun y ↦ by
            have := (abs_le.mp (hB y)).2
            simp only [Pi.smul_apply, smul_eq_mul]
            nlinarith [show 0 ≤ t by linarith]) n
        exact h1.trans (le_csSup hbdd ⟨x₀, rfl⟩)
      have htend := Dynamics.tendsto_log_sftPartitionSum_div (T := T) (ψ := t • A)
        (M := |t| * B) (fun y ↦ by
          simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
            mul_le_mul_of_nonneg_left (hB y) (abs_nonneg t))
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn ↦
        div_nonneg (Real.log_nonneg (hn_ge n hn)) (Nat.cast_nonneg n)⟩)
    exact ge_of_tendsto (Dynamics.tendsto_sftTopologicalPressure_div_atTop hB)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg (ht_nonneg t ht) ht.le)
  exact le_antisymm hle hge

private lemma manePotential_le_neg_one_of_minimal_bad {ι : Type*}
    {T : ι → ι → Prop} (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (hA_nonpos : ∀ y, A y ≤ 0)
    (P : Dynamics.OneSidedMarkovSpace T → Prop)
    (hP_bad : ∀ z, P z → A z ≤ -1)
    (hP_loc : ∀ x z, (∀ j ≤ 1, z.1 j = x.1 j) → (P z ↔ P x))
    {x : Dynamics.OneSidedMarkovSpace T}
    (hx : ∃ m : ℕ, P ((Dynamics.oneSidedMarkovShift T)^[m] x)) :
    manePotential T A x x ≤ ((-1 : ℝ) : WithBot ℝ) := by
  classical
  let m := Nat.find hx
  have hm_spec : P ((Dynamics.oneSidedMarkovShift T)^[m] x) := Nat.find_spec hx
  have hle_eps : manePotentialEps T A ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) x x ≤
      ((-1 : ℝ) : WithBot ℝ) := by
    rw [manePotentialEps_def]
    refine ciSup_le' fun n ↦ ciSup_le' fun _ ↦ ciSup_le' fun z ↦
      ciSup_le' fun hz_shift ↦ ciSup_le' fun hdist ↦ ?_
    have hagree : Dynamics.OneSidedAgreesUpTo (m + 2) x z :=
      sftDist_lt_pow_iff.mp hdist
    have hmn : m < n := by
      by_contra! hnm
      have hagree_sh : ∀ j ≤ 1, ((Dynamics.oneSidedMarkovShift T)^[m - n] x).1 j =
          ((Dynamics.oneSidedMarkovShift T)^[m] x).1 j := by
        intro j hj
        rw [Dynamics.oneSidedMarkovShift_iterate_val_apply,
          Dynamics.oneSidedMarkovShift_iterate_val_apply]
        have heq1 : ((Dynamics.oneSidedMarkovShift T)^[n] z).1 (j + (m - n)) =
            x.1 (j + (m - n)) := by rw [hz_shift]
        rw [Dynamics.oneSidedMarkovShift_iterate_val_apply,
          show j + (m - n) + n = j + m by omega] at heq1
        rw [← heq1]
        exact (hagree (j + m) (by omega)).symm
      have hP_mn : P ((Dynamics.oneSidedMarkovShift T)^[m - n] x) :=
        (hP_loc ((Dynamics.oneSidedMarkovShift T)^[m] x)
          ((Dynamics.oneSidedMarkovShift T)^[m - n] x) hagree_sh).mpr hm_spec
      exact Nat.find_min hx (show m - n < m by omega) hP_mn
    have hagree_zm : ∀ j ≤ 1, ((Dynamics.oneSidedMarkovShift T)^[m] z).1 j =
        ((Dynamics.oneSidedMarkovShift T)^[m] x).1 j := by
      intro j hj
      rw [Dynamics.oneSidedMarkovShift_iterate_val_apply,
        Dynamics.oneSidedMarkovShift_iterate_val_apply]
      exact (hagree (j + m) (by omega)).symm
    have hPz : P ((Dynamics.oneSidedMarkovShift T)^[m] z) :=
      (hP_loc ((Dynamics.oneSidedMarkovShift T)^[m] x)
        ((Dynamics.oneSidedMarkovShift T)^[m] z) hagree_zm).mpr hm_spec
    have hAm : A ((Dynamics.oneSidedMarkovShift T)^[m] z) ≤ -1 := hP_bad _ hPz
    have hsum_le : birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z ≤
        A ((Dynamics.oneSidedMarkovShift T)^[m] z) := by
      rw [birkhoffSum]
      have hsplit := Finset.add_sum_erase (Finset.range n)
        (fun k ↦ A ((Dynamics.oneSidedMarkovShift T)^[k] z)) (Finset.mem_range.mpr hmn)
      have hrest : ∑ k ∈ (Finset.range n).erase m,
          A ((Dynamics.oneSidedMarkovShift T)^[k] z) ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ hA_nonpos _
      linarith
    exact WithBot.coe_le_coe.mpr (hsum_le.trans hAm)
  exact (manePotential_le_manePotentialEps T A (by positivity) x x).trans hle_eps

end SharedSymbolicHelpers

section GoldenMeanCounterexamples

/-- Golden-mean potential $A_{\mathrm{gm}}(x) = -\mathbf{1}_{x_0 = 1 \wedge x_1 = 1}$ on the full
one-sided shift over $\mathrm{Fin}\ 2$. -/
@[expose] noncomputable def goldenMeanPotential
    (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))) : ℝ :=
  if x.1 0 = 1 ∧ x.1 1 = 1 then -1 else 0

lemma goldenMeanPotential_apply (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))) :
    goldenMeanPotential x = if x.1 0 = 1 ∧ x.1 1 = 1 then -1 else 0 := rfl

/-- Golden-mean subshift $K_{\mathrm{gm}} \subseteq \{0, 1\}^{\mathbb{N}}$ forbidding adjacent
`1`s. -/
@[expose] def goldenMeanSubshift :
    Set (Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))) :=
  {x | ∀ k : ℕ, ¬ (x.1 k = 1 ∧ x.1 (k + 1) = 1)}

lemma mem_goldenMeanSubshift_iff
    {x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))} :
    x ∈ goldenMeanSubshift ↔ ∀ k : ℕ, ¬ (x.1 k = 1 ∧ x.1 (k + 1) = 1) := Iff.rfl

private lemma goldenMeanPotential_nonpos
    (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))) :
    goldenMeanPotential x ≤ 0 := by
  rw [goldenMeanPotential_apply]; split_ifs <;> norm_num

private lemma goldenMeanPotential_holder :
    Dynamics.IsOneSidedHolder (1 / 2) goldenMeanPotential :=
  isOneSidedHolder_of_coord_bounded goldenMeanPotential 2 1 zero_le_one
    (fun x ↦ by rw [goldenMeanPotential_apply]; split_ifs <;> norm_num)
    (fun x y hxy ↦ by
      rw [goldenMeanPotential_apply, goldenMeanPotential_apply, hxy 0 (by omega), hxy 1 (by omega)])

private lemma manePotential_goldenMean_eq_zero_of_mem
    {x y : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))}
    (hx : x ∈ goldenMeanSubshift) (_hy : y ∈ goldenMeanSubshift) :
    manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x y = 0 := by
  refine le_antisymm (manePotential_nonpos goldenMeanPotential_nonpos x y) ?_
  refine (le_manePotential_iff_of_nonpos le_rfl).mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_two_zpow_lt hε
  let z : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2)) :=
    ⟨fun k ↦ if k ≤ N then x.1 k else if k = N + 1 then (0 : Fin 2) else y.1 (k - (N + 2)),
      fun _ ↦ trivial⟩
  have hz_shift :
      (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[N + 2] z = y := by
    ext k
    rw [Dynamics.oneSidedMarkovShift_iterate_val_apply]
    dsimp [z]
    rw [ite_eq_right (by omega : ¬ k + (N + 2) ≤ N),
      ite_eq_right (by omega : ¬ k + (N + 2) = N + 1), Nat.add_sub_cancel]
  have hz_dist : sftDist x z < ε := by
    refine (sftDist_le_pow_iff.mpr fun k hk ↦ ?_).trans_lt hN
    dsimp [z]
    rw [ite_eq_left (by omega : k ≤ N)]
  have hz_sum :
      birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))
        goldenMeanPotential (N + 2) z = 0 := by
    rw [birkhoffSum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [goldenMeanPotential_apply, ite_eq_right_iff]
    rintro ⟨h0, h1⟩
    rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add] at h0
    rw [Dynamics.oneSidedMarkovShift_iterate_val_apply] at h1
    dsimp [z] at h0 h1
    by_cases hkN : k < N
    · rw [ite_eq_left (by omega : k ≤ N)] at h0
      rw [ite_eq_left (by omega : 1 + k ≤ N)] at h1
      exact absurd ⟨h0, by simpa [add_comm] using h1⟩ (mem_goldenMeanSubshift_iff.mp hx k)
    · by_cases hk_eq : k = N
      · subst hk_eq
        rw [ite_eq_right (by omega : ¬ 1 + k ≤ k), ite_eq_left (by omega : 1 + k = k + 1)] at h1
        exact absurd h1 (by decide)
      · have hk1 : k = N + 1 := by omega
        subst hk1
        rw [ite_eq_right (by omega : ¬ N + 1 ≤ N), ite_eq_left rfl] at h0
        exact absurd h0 (by decide)
  exact (WithBot.coe_le_coe.mpr hz_sum.ge).trans
    (birkhoffSum_le_manePotentialEps goldenMeanPotential_nonpos (by omega) hz_shift hz_dist)

private lemma aubrySet_goldenMean_eq :
    aubrySet (Dynamics.FullRel (Fin 2)) goldenMeanPotential = goldenMeanSubshift := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    rw [mem_goldenMeanSubshift_iff] at hnot
    push Not at hnot
    have hex : ∃ m : ℕ,
        (((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[m] x).1 0 = 1 ∧
         ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[m] x).1 1 = 1) := by
      obtain ⟨m, hm⟩ := hnot
      refine ⟨m, ?_, ?_⟩
      · simpa [Dynamics.oneSidedMarkovShift_iterate_val_apply] using hm.1
      · simpa [Dynamics.oneSidedMarkovShift_iterate_val_apply, add_comm] using hm.2
    have hle := manePotential_le_neg_one_of_minimal_bad goldenMeanPotential
      goldenMeanPotential_nonpos
      (fun w ↦ w.1 0 = 1 ∧ w.1 1 = 1)
      (fun w hw ↦ by rw [goldenMeanPotential_apply, ite_eq_left hw])
      (fun a b hab ↦ by rw [hab 0 (by omega), hab 1 (by omega)])
      hex
    rw [mem_aubrySet_iff.mp hx] at hle
    exact absurd (WithBot.coe_le_coe.mp (by simpa using hle)) (by norm_num)
  · intro hx
    exact mem_aubrySet_iff.mpr (manePotential_goldenMean_eq_zero_of_mem hx hx)

/-- **Counterexample to literal `lem-finitcosts3` (`main.tex:597`) and `main.tex:1120`**:
on the primitive full 2-shift with the $(1/2)$-Hölder nonpositive golden-mean potential
$A_{\mathrm{gm}}$, every standing assumption holds (`m(A_gm) = 0`, `∃ x, A_gm x ≠ 0`, unique
irreducible component $K_{\mathrm{gm}}$ of maximal entropy $h > 0$), yet
$S^{\mathrm{ext}}(K_{\mathrm{gm}}, K_{\mathrm{gm}}) = \bot$ because $0^\infty \in K_{\mathrm{gm}}$
has only $0^\infty$ and $1 \cdot 0^\infty$ as 1-step preimages, both in $K_{\mathrm{gm}}$. -/
theorem counterexample_lem_finitcosts3 :
    (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 2))).IsPrimitive ∧
    Dynamics.IsOneSidedHolder (1 / 2) goldenMeanPotential ∧
    (∀ x, goldenMeanPotential x ≤ 0) ∧
    Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 2)) goldenMeanPotential = 0 ∧
    (∃ x, goldenMeanPotential x ≠ 0) ∧
    IsIrreducibleComponent (Dynamics.FullRel (Fin 2)) goldenMeanPotential goldenMeanSubshift ∧
    0 < subshiftEntropy (Dynamics.FullRel (Fin 2)) goldenMeanSubshift ∧
    subshiftEntropy (Dynamics.FullRel (Fin 2)) goldenMeanSubshift =
      Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 2)) goldenMeanPotential ∧
    (∀ C : Set (Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))),
      IsIrreducibleComponent (Dynamics.FullRel (Fin 2)) goldenMeanPotential C →
      C = goldenMeanSubshift) ∧
    externalCost (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      goldenMeanSubshift goldenMeanSubshift = ⊥ := by
  have hprim : (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 2))).IsPrimitive :=
    Dynamics.isPrimitive_transitionMatrix_fullRel
  have hm0 : Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 2)) goldenMeanPotential = 0 :=
    maxErgodicAverage_eq_zero_of_nonpos_of_fixed goldenMeanPotential_nonpos
      ⟨1, fun x ↦ by rw [goldenMeanPotential_apply]; split_ifs <;> norm_num⟩
      (Dynamics.constOneSidedFull 0) rfl
      (by simp [goldenMeanPotential_apply])
  have hne : ∃ x, goldenMeanPotential x ≠ 0 :=
    ⟨Dynamics.constOneSidedFull 1, by simp [goldenMeanPotential_apply]⟩
  have h0_mem : Dynamics.constOneSidedFull (0 : Fin 2) ∈ goldenMeanSubshift := by
    intro k; simp
  have hcomp : IsIrreducibleComponent (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      goldenMeanSubshift := by
    refine ⟨Dynamics.constOneSidedFull 0, aubrySet_goldenMean_eq.symm ▸ h0_mem, ?_⟩
    ext y
    constructor
    · intro hy
      rw [Set.mem_ofPred_eq, aubryRel_iff,
        manePotential_goldenMean_eq_zero_of_mem h0_mem hy,
        manePotential_goldenMean_eq_zero_of_mem hy h0_mem, add_zero]
    · intro hy
      rw [← aubrySet_goldenMean_eq]
      exact mem_aubrySet_right_of_aubryRel goldenMeanPotential_holder
        goldenMeanPotential_nonpos hy
  have huniq : ∀ C, IsIrreducibleComponent (Dynamics.FullRel (Fin 2)) goldenMeanPotential C →
      C = goldenMeanSubshift := by
    rintro C ⟨x₀, hx₀, rfl⟩
    rw [aubrySet_goldenMean_eq] at hx₀
    ext y
    constructor
    · intro hy
      rw [← aubrySet_goldenMean_eq]
      exact mem_aubrySet_right_of_aubryRel goldenMeanPotential_holder
        goldenMeanPotential_nonpos hy
    · intro hy
      rw [Set.mem_ofPred_eq, aubryRel_iff,
        manePotential_goldenMean_eq_zero_of_mem hx₀ hy,
        manePotential_goldenMean_eq_zero_of_mem hy hx₀, add_zero]
  have hent_eq : subshiftEntropy (Dynamics.FullRel (Fin 2)) goldenMeanSubshift =
      Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 2)) goldenMeanPotential := by
    obtain ⟨C, hC, hC_ent⟩ := exists_irreducibleComponent_entropy_eq hprim
      goldenMeanPotential_holder goldenMeanPotential_nonpos hm0
    rwa [huniq C hC] at hC_ent
  have hent_pos : 0 < subshiftEntropy (Dynamics.FullRel (Fin 2)) goldenMeanSubshift := by
    rw [subshiftEntropy_def]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.log 2 / 3)
      (le_csInf ((Set.nonempty_Ici (a := (1 : ℕ))).image _) ?_)
    rintro _ ⟨n, hn1, rfl⟩
    have hn1' : 1 ≤ n := hn1
    by_cases hn2 : 2 ≤ n
    · let half := n / 2
      let f : (Fin half → Fin 2) →
          {w : Fin n → Fin 2 // IsSubshiftWord _ goldenMeanSubshift n w} :=
        fun u ↦
          let seq : ℕ → Fin 2 := fun k ↦
            if k % 2 = 0 then 0 else if hlt : k / 2 < half then u ⟨k / 2, hlt⟩ else 0
          have hseq : (⟨seq, fun _ ↦ trivial⟩ :
              Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))) ∈ goldenMeanSubshift := by
            intro k ⟨h0, h1⟩
            rcases Nat.mod_two_eq_zero_or_one k with hk | hk
            · simp [seq, hk] at h0
            · have hk1 : (k + 1) % 2 = 0 := by omega
              simp [seq, hk1] at h1
          ⟨fun j ↦ seq j.1, ⟨⟨seq, fun _ ↦ trivial⟩, hseq, fun _ ↦ rfl⟩⟩
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ hu
        ext i
        have hval := congrFun (congrArg Subtype.val hu) ⟨2 * i.1 + 1, by omega⟩
        dsimp [f] at hval
        have hm1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
        have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
        rw [ite_eq_right hm1, ite_eq_right hm1,
          dite_eq_left (by omega : (2 * i.1 + 1) / 2 < half),
          dite_eq_left (by omega : (2 * i.1 + 1) / 2 < half)] at hval
        have hi_eq : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin half) = i := Fin.ext hd1
        exact congrArg Fin.val (by simpa [hi_eq] using hval)
      let _ := Fintype.ofFinite {w : Fin n → Fin 2 //
        IsSubshiftWord (Dynamics.FullRel (Fin 2)) goldenMeanSubshift n w}
      have hcard_le :
          2 ^ half ≤ subshiftWordCount (Dynamics.FullRel (Fin 2)) goldenMeanSubshift n := by
        rw [subshiftWordCount_def, Nat.card_eq_fintype_card]
        simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
      have hpow_le : (2 : ℝ) ^ ((n : ℝ) / 3) ≤
          (subshiftWordCount _ goldenMeanSubshift n : ℝ) := by
        have hhalf_ge : (n : ℝ) / 3 ≤ (half : ℝ) := by
          have : (n : ℝ) ≤ 3 * (half : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * half)
          linarith
        calc (2 : ℝ) ^ ((n : ℝ) / 3) ≤ (2 : ℝ) ^ (half : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf_ge
          _ = ((2 ^ half : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
          _ ≤ _ := by exact_mod_cast hcard_le
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc Real.log 2 / 3 = ((n : ℝ) / 3 * Real.log 2) / (n : ℝ) := by field_simp [hn0]
        _ ≤ _ := hdiv
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      let _ := Fintype.ofFinite {w : Fin 1 → Fin 2 //
        IsSubshiftWord (Dynamics.FullRel (Fin 2)) goldenMeanSubshift 1 w}
      let g : Fin 2 → {w : Fin 1 → Fin 2 //
          IsSubshiftWord (Dynamics.FullRel (Fin 2)) goldenMeanSubshift 1 w} := fun a ↦
        let htriv : Dynamics.FullRel (Fin 2) a ((Dynamics.constOneSidedFull (0 : Fin 2)).1 0) :=
          trivial
        ⟨fun _ ↦ a, ⟨Dynamics.oneSidedMarkovCons a (Dynamics.constOneSidedFull 0) htriv,
          fun k ⟨_, hk1⟩ ↦ by
            cases k with
            | zero => change (0 : Fin 2) = 1 at hk1; exact absurd hk1 (by decide)
            | succ m => change (0 : Fin 2) = 1 at hk1; exact absurd hk1 (by decide),
          fun j ↦ by
            rw [Fin.eq_zero j, Fin.val_zero, Dynamics.oneSidedMarkovCons_val_zero]⟩⟩
      have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ congrFun (congrArg Subtype.val h) 0
      have hcard1 : 2 ≤ subshiftWordCount (Dynamics.FullRel (Fin 2)) goldenMeanSubshift 1 := by
        rw [subshiftWordCount_def, Nat.card_eq_fintype_card]
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hg_inj
      have hlog1 : Real.log 2 ≤
          Real.log (subshiftWordCount (Dynamics.FullRel (Fin 2)) goldenMeanSubshift 1) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hcard1)
      dsimp only
      rw [Nat.cast_one, div_one]
      linarith
  have hbot : externalCost (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      goldenMeanSubshift goldenMeanSubshift = ⊥ := by
    rw [externalCost_def, ← le_bot_iff]
    refine (ciInf_le' _ (Dynamics.constOneSidedFull 0)).trans ?_
    rw [ciInf_pos h0_mem]
    refine ciSup_le' fun z ↦ ciSup_le' fun hz_shift ↦ ciSup_le' fun hz_not ↦ ?_
    exfalso; apply hz_not; intro k ⟨h0, h1⟩
    cases k with
    | zero =>
      have hz1 : z.1 1 = 0 := by
        simpa [Dynamics.oneSidedMarkovShift_val_apply] using congrArg (fun u ↦ u.1 0) hz_shift
      exact (by decide : (0 : Fin 2) ≠ 1) (hz1 ▸ h1)
    | succ m =>
      have hzm : z.1 (m + 1) = 0 := by
        simpa [Dynamics.oneSidedMarkovShift_val_apply] using congrArg (fun u ↦ u.1 m) hz_shift
      exact (by decide : (0 : Fin 2) ≠ 1) (hzm ▸ h0)
  exact ⟨hprim, goldenMeanPotential_holder, goldenMeanPotential_nonpos, hm0, hne,
    hcomp, hent_pos, hent_eq, huniq, hbot⟩

private lemma manePotential_goldenMean_constOne_eq_bot
    {y : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))}
    (hy0 : ∃ m : ℕ, y.1 m = 0) :
    manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      (Dynamics.constOneSidedFull 1) y = ⊥ := by
  obtain ⟨m, hm⟩ := hy0
  have hle_neg : ∀ K : ℕ,
      manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential
        (Dynamics.constOneSidedFull 1) y ≤ ((-(K : ℝ) : ℝ) : WithBot ℝ) := by
    intro K
    let N := K + m + 1
    refine (manePotential_le_manePotentialEps (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      (by positivity : 0 < (2 : ℝ) ^ (-(N : ℤ))) (Dynamics.constOneSidedFull 1) y).trans ?_
    rw [manePotentialEps_def]
    refine ciSup_le' fun n ↦ ciSup_le' fun _ ↦ ciSup_le' fun z ↦
      ciSup_le' fun hz_shift ↦ ciSup_le' fun hdist ↦ ?_
    have hagree : Dynamics.OneSidedAgreesUpTo (N + 1) (Dynamics.constOneSidedFull 1) z :=
      sftDist_lt_pow_iff.mp hdist
    have hmn : N + 1 ≤ m + n := by
      by_contra! hlt
      have h1 : z.1 (m + n) = (1 : Fin 2) := (hagree (m + n) hlt).symm
      have h0 : z.1 (m + n) = 0 := by
        rw [← hm, ← hz_shift, Dynamics.oneSidedMarkovShift_iterate_val_apply]
      exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
    have hKn : K ≤ n := by omega
    have hsum_le : birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))
        goldenMeanPotential n z ≤ -(K : ℝ) := by
      rw [birkhoffSum]
      have hsplit := Finset.sum_le_sum_of_subset_of_nonpos
        (f := fun k ↦ goldenMeanPotential
          ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[k] z))
        (Finset.range_mono hKn) (fun k _ _ ↦ goldenMeanPotential_nonpos _)
      have hconst : ∑ k ∈ Finset.range K,
          goldenMeanPotential ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[k] z) =
          -(K : ℝ) := by
        have heq : ∀ k ∈ Finset.range K,
            goldenMeanPotential
              ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)))^[k] z) = -1 := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [goldenMeanPotential_apply, ite_eq_left]
          refine ⟨?_, ?_⟩
          · rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add]
            exact (hagree k (by omega)).symm
          · rw [Dynamics.oneSidedMarkovShift_iterate_val_apply]
            exact (hagree (1 + k) (by omega)).symm
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      linarith
    exact WithBot.coe_le_coe.mpr hsum_le
  cases hval : manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential
      (Dynamics.constOneSidedFull 1) y with
  | bot => rfl
  | coe r =>
    obtain ⟨K, hK⟩ := exists_nat_gt (-r)
    have hle := hle_neg K
    rw [hval, WithBot.coe_le_coe] at hle
    linarith

/-- **Counterexample to literal `lemaManebon` item 2 (`main.tex:472`, `main.tex:294`)**:
on the same primitive system `(FullRel (Fin 2), goldenMeanPotential)` with
$x = 1^\infty \notin \Omega$, $S(1^\infty, 0^\infty) = \bot$ while $S(1^\infty, 1^\infty) = -1$,
and along the convergent sequence $y_k = 1^k 0^\infty \to 1^\infty$ we have
$S(1^\infty, y_k) = \bot$ for every $k \in \mathbb{N}$, so $y \mapsto S(x, y)$ is neither
real-valued nor continuous/Lipschitz when $x \notin \Omega$. -/
theorem counterexample_lemaManebon_item2 :
    (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 2))).IsPrimitive ∧
    Dynamics.IsOneSidedHolder (1 / 2) goldenMeanPotential ∧
    (∀ x, goldenMeanPotential x ≤ 0) ∧
    Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 2)) goldenMeanPotential = 0 ∧
    (let x := Dynamics.constOneSidedFull (1 : Fin 2)
     let y := Dynamics.constOneSidedFull (0 : Fin 2)
     let ySeq : ℕ → Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2)) :=
       fun k ↦ ⟨fun n ↦ if n < k then 1 else 0, fun _ ↦ trivial⟩
     x ∉ aubrySet (Dynamics.FullRel (Fin 2)) goldenMeanPotential ∧
     manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x y = ⊥ ∧
     manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x x = ((-1 : ℝ) : WithBot ℝ) ∧
     Tendsto ySeq atTop (𝓝 x) ∧
     (∀ k : ℕ, manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x (ySeq k) = ⊥) ∧
     ¬ ∃ f : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2)) → ℝ,
       ∀ z, manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x z =
         (f z : WithBot ℝ)) := by
  have hm0 : Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 2)) goldenMeanPotential = 0 :=
    maxErgodicAverage_eq_zero_of_nonpos_of_fixed goldenMeanPotential_nonpos
      ⟨1, fun x ↦ by rw [goldenMeanPotential_apply]; split_ifs <;> norm_num⟩
      (Dynamics.constOneSidedFull 0) rfl
      (by simp [goldenMeanPotential_apply])
  let x := Dynamics.constOneSidedFull (1 : Fin 2)
  let y := Dynamics.constOneSidedFull (0 : Fin 2)
  let ySeq : ℕ → Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2)) :=
    fun k ↦ ⟨fun n ↦ if n < k then 1 else 0, fun _ ↦ trivial⟩
  have hx_not : x ∉ aubrySet (Dynamics.FullRel (Fin 2)) goldenMeanPotential := by
    rw [aubrySet_goldenMean_eq, mem_goldenMeanSubshift_iff]
    push Not; exact ⟨0, by simp [x]⟩
  have hxy_bot : manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x y = ⊥ :=
    manePotential_goldenMean_constOne_eq_bot ⟨0, rfl⟩
  have hxx_eq : manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x x =
      ((-1 : ℝ) : WithBot ℝ) := by
    have hshift : Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 2)) x = x := rfl
    rw [manePotential_eq_of_shift goldenMeanPotential_holder goldenMeanPotential_nonpos hshift]
    simp [x, goldenMeanPotential_apply]
  have hySeq_tend : Tendsto ySeq atTop (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro j
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨j + 1, fun k hk ↦ ?_⟩)
    dsimp [ySeq, x]; rw [ite_eq_left (by omega : j < k)]
  have hySeq_bot : ∀ k : ℕ,
      manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x (ySeq k) = ⊥ := fun k ↦
    manePotential_goldenMean_constOne_eq_bot ⟨k, by dsimp [ySeq]; simp⟩
  have hno_real : ¬ ∃ f : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2)) → ℝ,
      ∀ z, manePotential (Dynamics.FullRel (Fin 2)) goldenMeanPotential x z =
        (f z : WithBot ℝ) := by
    rintro ⟨f, hf⟩
    have := hf y
    rw [hxy_bot] at this
    exact absurd this (by simp)
  exact ⟨Dynamics.isPrimitive_transitionMatrix_fullRel, goldenMeanPotential_holder,
    goldenMeanPotential_nonpos, hm0, hx_not, hxy_bot, hxx_eq, hySeq_tend, hySeq_bot, hno_real⟩

end GoldenMeanCounterexamples

section NonVacuityWitness

/-- Three-symbol test potential $A_{\mathrm{nv}}(x) = -\mathbf{1}_{x_0 = 2}$ on the full
one-sided shift over $\mathrm{Fin}\ 3$. -/
@[expose] noncomputable def twoSubshiftWitnessPotential
    (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))) : ℝ :=
  if x.1 0 = 2 then -1 else 0

lemma twoSubshiftWitnessPotential_apply
    (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))) :
    twoSubshiftWitnessPotential x = if x.1 0 = 2 then -1 else 0 := rfl

/-- Embedded binary subshift $K_{\mathrm{nv}} = \{x \in \{0, 1, 2\}^{\mathbb{N}} \mid \forall k,\
x_k \ne 2\}$. -/
@[expose] def twoSubshiftWitnessSet :
    Set (Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))) :=
  {x | ∀ k : ℕ, x.1 k ≠ 2}

lemma mem_twoSubshiftWitnessSet_iff
    {x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))} :
    x ∈ twoSubshiftWitnessSet ↔ ∀ k : ℕ, x.1 k ≠ 2 := Iff.rfl

private lemma twoSubshiftWitnessPotential_nonpos
    (x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))) :
    twoSubshiftWitnessPotential x ≤ 0 := by
  rw [twoSubshiftWitnessPotential_apply]; split_ifs <;> norm_num

private lemma twoSubshiftWitnessPotential_holder :
    Dynamics.IsOneSidedHolder (1 / 2) twoSubshiftWitnessPotential :=
  isOneSidedHolder_of_coord_bounded twoSubshiftWitnessPotential 1 1 zero_le_one
    (fun x ↦ by rw [twoSubshiftWitnessPotential_apply]; split_ifs <;> norm_num)
    (fun x y hxy ↦ by
      rw [twoSubshiftWitnessPotential_apply, twoSubshiftWitnessPotential_apply, hxy 0 (by omega)])

private lemma manePotential_witness_eq_zero_of_mem_left
    {x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))}
    (hx : x ∈ twoSubshiftWitnessSet)
    (y : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3))) :
    manePotential (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential x y = 0 := by
  refine le_antisymm (manePotential_nonpos twoSubshiftWitnessPotential_nonpos x y) ?_
  refine (le_manePotential_iff_of_nonpos le_rfl).mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_two_zpow_lt hε
  let z : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)) :=
    ⟨fun k ↦ if k ≤ N then x.1 k else y.1 (k - (N + 1)), fun _ ↦ trivial⟩
  have hz_shift :
      (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)))^[N + 1] z = y := by
    ext k; rw [Dynamics.oneSidedMarkovShift_iterate_val_apply]
    dsimp [z]; rw [ite_eq_right (by omega : ¬ k + (N + 1) ≤ N), Nat.add_sub_cancel]
  have hz_dist : sftDist x z < ε := by
    refine (sftDist_le_pow_iff.mpr fun k hk ↦ ?_).trans_lt hN
    dsimp [z]; rw [ite_eq_left (by omega : k ≤ N)]
  have hz_sum :
      birkhoffSum (Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)))
        twoSubshiftWitnessPotential (N + 1) z = 0 := by
    rw [birkhoffSum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [twoSubshiftWitnessPotential_apply, ite_eq_right_iff]
    intro h0
    rw [Dynamics.oneSidedMarkovShift_iterate_val_apply, zero_add] at h0
    dsimp [z] at h0
    rw [ite_eq_left (by omega : k ≤ N)] at h0
    exact absurd h0 (mem_twoSubshiftWitnessSet_iff.mp hx k)
  exact (WithBot.coe_le_coe.mpr hz_sum.ge).trans
    (birkhoffSum_le_manePotentialEps twoSubshiftWitnessPotential_nonpos (by omega) hz_shift hz_dist)

private lemma aubrySet_witness_eq :
    aubrySet (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential = twoSubshiftWitnessSet := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    rw [mem_twoSubshiftWitnessSet_iff] at hnot
    push Not at hnot
    have hex : ∃ m : ℕ,
        ((Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)))^[m] x).1 0 = 2 := by
      obtain ⟨m, hm⟩ := hnot
      exact ⟨m, by simpa [Dynamics.oneSidedMarkovShift_iterate_val_apply] using hm⟩
    have hle := manePotential_le_neg_one_of_minimal_bad twoSubshiftWitnessPotential
      twoSubshiftWitnessPotential_nonpos
      (fun w ↦ w.1 0 = 2)
      (fun w hw ↦ by rw [twoSubshiftWitnessPotential_apply, ite_eq_left hw])
      (fun a b hab ↦ by rw [hab 0 (by omega)])
      hex
    rw [mem_aubrySet_iff.mp hx] at hle
    exact absurd (WithBot.coe_le_coe.mp (by simpa using hle)) (by norm_num)
  · intro hx
    exact mem_aubrySet_iff.mpr (manePotential_witness_eq_zero_of_mem_left hx x)

/-- **Joint positive-entropy non-vacuity witness for `theoA` and `theoB_real`**:
on the primitive full 3-shift with potential `twoSubshiftWitnessPotential`, every standing and
local hypothesis of `theoA` and `theoB_real` holds jointly (including `hpre` and unique
maximal-entropy component `twoSubshiftWitnessSet` with $h = \log 2 > 0$), yielding
$S^{\mathrm{ext}}(K_{\mathrm{nv}}, K_{\mathrm{nv}}) = -1$, $P(\beta A_{\mathrm{nv}}) - \log 2 > 0$,
and
$-1 \le \liminf_{\beta \to +\infty} \beta^{-1} \log(P(\beta A_{\mathrm{nv}}) - \log 2) \le 0$. -/
theorem nonvacuity_theoA_and_theoB_real :
    (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 3))).IsPrimitive ∧
    Dynamics.IsOneSidedHolder (1 / 2) twoSubshiftWitnessPotential ∧
    (∀ x, twoSubshiftWitnessPotential x ≤ 0) ∧
    Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential = 0 ∧
    (∃ x, twoSubshiftWitnessPotential x ≠ 0) ∧
    IsIrreducibleComponent (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential
      twoSubshiftWitnessSet ∧
    subshiftEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet = Real.log 2 ∧
    0 < Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential ∧
    externalCost (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential
      twoSubshiftWitnessSet twoSubshiftWitnessSet = ((-1 : ℝ) : WithBot ℝ) ∧
    (∀ β : ℝ, 0 ≤ β →
      0 < Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin 3))
        (β • twoSubshiftWitnessPotential) -
        Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential) ∧
    (-1 : ℝ) ≤
      Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin 3))
          (β • twoSubshiftWitnessPotential) -
          Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential))
        atTop ∧
    Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
      (Dynamics.sftTopologicalPressure (Dynamics.FullRel (Fin 3))
        (β • twoSubshiftWitnessPotential) -
        Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential))
      atTop ≤ 0 := by
  have hprim : (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 3))).IsPrimitive :=
    Dynamics.isPrimitive_transitionMatrix_fullRel
  have hm0 : Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 3))
      twoSubshiftWitnessPotential = 0 :=
    maxErgodicAverage_eq_zero_of_nonpos_of_fixed twoSubshiftWitnessPotential_nonpos
      ⟨1, fun x ↦ by rw [twoSubshiftWitnessPotential_apply]; split_ifs <;> norm_num⟩
      (Dynamics.constOneSidedFull 0) rfl
      (by simp [twoSubshiftWitnessPotential_apply])
  have hne : ∃ x, twoSubshiftWitnessPotential x ≠ 0 :=
    ⟨Dynamics.constOneSidedFull 2, by simp [twoSubshiftWitnessPotential_apply]⟩
  have h0_mem : Dynamics.constOneSidedFull (0 : Fin 3) ∈ twoSubshiftWitnessSet := fun _ ↦ by
    change (0 : Fin 3) ≠ 2; decide
  have hcomp : IsIrreducibleComponent (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential
      twoSubshiftWitnessSet := by
    refine ⟨Dynamics.constOneSidedFull 0, aubrySet_witness_eq.symm ▸ h0_mem, ?_⟩
    ext y
    constructor
    · intro hy
      rw [Set.mem_ofPred_eq, aubryRel_iff,
        manePotential_witness_eq_zero_of_mem_left h0_mem y,
        manePotential_witness_eq_zero_of_mem_left hy (Dynamics.constOneSidedFull 0), add_zero]
    · intro hy
      rw [← aubrySet_witness_eq]
      exact mem_aubrySet_right_of_aubryRel twoSubshiftWitnessPotential_holder
        twoSubshiftWitnessPotential_nonpos hy
  have huniq : ∀ C, IsIrreducibleComponent (Dynamics.FullRel (Fin 3))
      twoSubshiftWitnessPotential C →
      subshiftEntropy (Dynamics.FullRel (Fin 3)) C =
        Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential →
      C = twoSubshiftWitnessSet := by
    rintro C ⟨x₀, hx₀, rfl⟩ _
    rw [aubrySet_witness_eq] at hx₀
    ext y
    constructor
    · intro hy
      rw [← aubrySet_witness_eq]
      exact mem_aubrySet_right_of_aubryRel twoSubshiftWitnessPotential_holder
        twoSubshiftWitnessPotential_nonpos hy
    · intro hy
      rw [Set.mem_ofPred_eq, aubryRel_iff,
        manePotential_witness_eq_zero_of_mem_left hx₀ y,
        manePotential_witness_eq_zero_of_mem_left hy x₀, add_zero]
  have hsub_ent_eq : subshiftEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet =
      Dynamics.groundStateEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential := by
    obtain ⟨C, hC, hC_ent⟩ := exists_irreducibleComponent_entropy_eq hprim
      twoSubshiftWitnessPotential_holder twoSubshiftWitnessPotential_nonpos hm0
    rwa [huniq C hC hC_ent] at hC_ent
  have hlog2_eq :
      subshiftEntropy (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet = Real.log 2 := by
    have hcnt (n : ℕ) : subshiftWordCount (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet n =
        2 ^ n := by
      let _ := Fintype.ofFinite {w : Fin n → Fin 3 //
        IsSubshiftWord (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet n w}
      rw [subshiftWordCount_def, Nat.card_eq_fintype_card]
      let e : {w : Fin n → Fin 3 // IsSubshiftWord (Dynamics.FullRel (Fin 3))
          twoSubshiftWitnessSet n w} ≃ (Fin n → Fin 2) :=
        { toFun := fun w j ↦ ⟨(w.1 j).1, by
            obtain ⟨x, hx, hxw⟩ := w.2
            have hx2 := mem_twoSubshiftWitnessSet_iff.mp hx j.1
            have := congrArg Fin.val (hxw j)
            have hne2 : (w.1 j).1 ≠ 2 := fun h ↦ hx2 (Fin.ext (this.trans h))
            omega⟩
          invFun := fun u ↦
            ⟨fun j ↦ ⟨(u j).1, lt_trans (u j).isLt (by decide)⟩,
              ⟨⟨fun k ↦ if hk : k < n then
                  ⟨(u ⟨k, hk⟩).1, lt_trans (u ⟨k, hk⟩).isLt (by decide)⟩ else 0,
                  fun _ ↦ trivial⟩,
                fun k ↦ by
                  dsimp only
                  split_ifs with hk
                  · exact Fin.ne_of_val_ne (Nat.ne_of_lt (u ⟨k, hk⟩).isLt)
                  · decide,
                fun j ↦ by simp [j.isLt]⟩⟩
          left_inv := fun w ↦ Subtype.ext (funext fun j ↦ Fin.ext rfl)
          right_inv := fun u ↦ funext fun j ↦ Fin.ext rfl }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [subshiftEntropy_def]
    have himg : ((fun n : ℕ ↦
        Real.log (subshiftWordCount (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessSet n) /
          (n : ℝ)) '' Set.Ici 1) = {Real.log 2} := by
      ext r
      constructor
      · rintro ⟨n, hn, rfl⟩
        have hn1 : 1 ≤ n := hn
        dsimp only
        rw [hcnt n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
        rfl
      · rintro rfl
        refine ⟨1, Set.mem_Ici.mpr le_rfl, ?_⟩
        dsimp only
        rw [hcnt 1]
        simp
    rw [himg, csInf_singleton]
  have hpre : ∀ x ∈ twoSubshiftWitnessSet,
      ∃ z : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)),
        Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)) z = x ∧
        z ∉ twoSubshiftWitnessSet := by
    intro x _
    let htriv : Dynamics.FullRel (Fin 3) (2 : Fin 3) (x.1 0) := trivial
    refine ⟨Dynamics.oneSidedMarkovCons 2 x htriv, shift_oneSidedMarkovCons _ _ _, fun hz ↦ ?_⟩
    have hz0 := mem_twoSubshiftWitnessSet_iff.mp hz 0
    rw [Dynamics.oneSidedMarkovCons_val_zero] at hz0
    exact hz0 rfl
  have hext_eq : externalCost (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential
      twoSubshiftWitnessSet twoSubshiftWitnessSet = ((-1 : ℝ) : WithBot ℝ) := by
    rw [externalCost_def]
    refine le_antisymm ?_ ?_
    · refine (ciInf_le' _ (Dynamics.constOneSidedFull 0)).trans ?_
      rw [ciInf_pos h0_mem]
      refine ciSup_le' fun z ↦ ciSup_le' fun hz_shift ↦ ciSup_le' fun hz_not ↦
        ciSup_le' fun y ↦ ciSup_le' fun hy ↦ ?_
      have hz0 : z.1 0 = 2 := by
        by_contra hne2
        apply hz_not; intro k
        cases k with
        | zero => exact hne2
        | succ m =>
          have hzm : z.1 (m + 1) = (Dynamics.constOneSidedFull (0 : Fin 3)).1 m :=
            congrArg (fun u ↦ u.1 m) hz_shift
          rw [hzm]; simp
      have hAz : twoSubshiftWitnessPotential z = -1 := by
        rw [twoSubshiftWitnessPotential_apply, ite_eq_left hz0]
      rw [manePotential_witness_eq_zero_of_mem_left hy z, zero_add, hAz]
    · refine le_ciInf fun x ↦ ?_
      by_cases hx : x ∈ twoSubshiftWitnessSet
      · rw [ciInf_pos hx]
        let htriv : Dynamics.FullRel (Fin 3) (2 : Fin 3) (x.1 0) := trivial
        let z := Dynamics.oneSidedMarkovCons (2 : Fin 3) x htriv
        have hz_shift : Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)) z = x := rfl
        have hz0_eq : z.1 0 = 2 := Dynamics.oneSidedMarkovCons_val_zero _ _ htriv
        have hz_not : z ∉ twoSubshiftWitnessSet := fun hz ↦
          absurd hz0_eq (mem_twoSubshiftWitnessSet_iff.mp hz 0)
        have hbddZ : BddAbove (Set.range fun z' ↦
            ⨆ (_ : Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)) z' = x)
              (_ : z' ∉ twoSubshiftWitnessSet) (y ∈ twoSubshiftWitnessSet),
              manePotential (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential y z' +
                (twoSubshiftWitnessPotential z' : WithBot ℝ)) :=
          ⟨(0 : WithBot ℝ), by
            rintro _ ⟨z', rfl⟩
            exact ciSup_le' fun _ ↦ ciSup_le' fun _ ↦ ciSup_le' fun y ↦ ciSup_le' fun _ ↦
              withBot_add_nonpos (manePotential_nonpos twoSubshiftWitnessPotential_nonpos y z')
                (WithBot.coe_le_coe.mpr (twoSubshiftWitnessPotential_nonpos z'))⟩
        have hbddY : BddAbove (Set.range fun y ↦
            ⨆ (_ : y ∈ twoSubshiftWitnessSet),
              manePotential (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential y z +
                (twoSubshiftWitnessPotential z : WithBot ℝ)) :=
          ⟨(0 : WithBot ℝ), by
            rintro _ ⟨y, rfl⟩
            exact ciSup_le' fun _ ↦
              withBot_add_nonpos (manePotential_nonpos twoSubshiftWitnessPotential_nonpos y z)
                (WithBot.coe_le_coe.mpr (twoSubshiftWitnessPotential_nonpos z))⟩
        refine (le_ciSup hbddZ z).trans' ?_
        rw [ciSup_pos hz_shift, ciSup_pos hz_not]
        refine (le_ciSup hbddY x).trans' ?_
        rw [ciSup_pos hx, manePotential_witness_eq_zero_of_mem_left hx z, zero_add,
          twoSubshiftWitnessPotential_apply, ite_eq_left hz0_eq]
      · rw [iInf, Set.range_eq_empty_iff.mpr ⟨fun h ↦ hx h⟩, WithBot.sInf_eq (by simp) (by simp)]
        simp only [Set.preimage_empty, Real.sInf_empty]
        exact WithBot.coe_le_coe.mpr (by norm_num)
  have hA_main := theoA hprim twoSubshiftWitnessPotential_holder
    twoSubshiftWitnessPotential_nonpos hm0 hne
  have hB_main := theoB_real hprim twoSubshiftWitnessPotential_holder
    twoSubshiftWitnessPotential_nonpos hm0 hne hcomp hsub_ent_eq hpre huniq
  have hunbot : (externalCost (Dynamics.FullRel (Fin 3)) twoSubshiftWitnessPotential
      twoSubshiftWitnessSet twoSubshiftWitnessSet).unbotD 0 = -1 := by
    rw [hext_eq]; rfl
  refine ⟨hprim, twoSubshiftWitnessPotential_holder, twoSubshiftWitnessPotential_nonpos, hm0, hne,
    hcomp, hlog2_eq, ?_, hext_eq, hA_main.1, ?_, hA_main.2.1⟩
  · rw [← hsub_ent_eq, hlog2_eq]; exact Real.log_pos (by norm_num)
  · simpa [hunbot] using hB_main.2.2

/-- **Non-vacuity sanity check for `theoA_coboundary`**:
for the shifted potential $A_{\mathrm{gen}}(x) = A_{\mathrm{nv}}(x) + 5$ with calibrated subaction
$V \equiv 0$, we have $m(A_{\mathrm{gen}}) = 5$, coboundary reduction $A' = A_{\mathrm{nv}}$, and
`theoA_coboundary` yields the nontrivial rate bound $-1 \le \liminf_{\beta \to +\infty} \dots$. -/
theorem nonvacuity_theoA_coboundary :
    let T := Dynamics.FullRel (Fin 3)
    let A_gen : Dynamics.OneSidedMarkovSpace T → ℝ := fun x ↦ twoSubshiftWitnessPotential x + 5
    Dynamics.IsOneSidedHolder (1 / 2) A_gen ∧
    Dynamics.maxErgodicAverage T A_gen = 5 ∧
    (∃ x, Dynamics.calibratedPotential T A_gen 0 (Dynamics.maxErgodicAverage T A_gen) x ≠ 0) ∧
    (⨆ (n : ℕ) (_ : 1 ≤ n) (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T))
      (_ : Function.Injective C)
      (_ : ∀ r : Fin n, IsIrreducibleComponent T
          (Dynamics.calibratedPotential T A_gen 0 (Dynamics.maxErgodicAverage T A_gen)) (C r) ∧
        subshiftEntropy T (C r) = Dynamics.groundStateEntropy T
          (Dynamics.calibratedPotential T A_gen 0 (Dynamics.maxErgodicAverage T A_gen))),
      maxPlusEigenvalue T
        (Dynamics.calibratedPotential T A_gen 0 (Dynamics.maxErgodicAverage T A_gen)) C) ≤
      ((Filter.liminf (fun β : ℝ ↦ β⁻¹ * Real.log
        (Dynamics.sftTopologicalPressure T (β • A_gen) -
          β * Dynamics.maxErgodicAverage T A_gen -
          Dynamics.groundStateEntropy T
            (Dynamics.calibratedPotential T A_gen 0 (Dynamics.maxErgodicAverage T A_gen))))
        atTop : ℝ) : WithBot ℝ) := by
  classical
  have hprim : (Matrix.transitionMatrix ℝ (Dynamics.FullRel (Fin 3))).IsPrimitive :=
    Dynamics.isPrimitive_transitionMatrix_fullRel
  let A_gen : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)) → ℝ :=
    fun x ↦ twoSubshiftWitnessPotential x + 5
  have hA_hol : Dynamics.IsOneSidedHolder (1 / 2) A_gen :=
    isOneSidedHolder_of_coord_bounded A_gen 1 6 (by norm_num)
      (fun x ↦ by
        dsimp [A_gen]; rw [twoSubshiftWitnessPotential_apply]; split_ifs <;> norm_num)
      (fun x y hxy ↦ by
        dsimp [A_gen]; rw [twoSubshiftWitnessPotential_apply, twoSubshiftWitnessPotential_apply,
          hxy 0 (by omega)])
  have hbd_nv : ∀ x, |twoSubshiftWitnessPotential x| ≤ 1 := fun x ↦ by
    rw [twoSubshiftWitnessPotential_apply]; split_ifs <;> norm_num
  have hm_nv := nonvacuity_theoA_and_theoB_real.2.2.2.1
  have hm_gen : Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 3)) A_gen = 5 := by
    dsimp [A_gen]
    rw [Dynamics.maxErgodicAverage_add_const hbd_nv 5, hm_nv, zero_add]
  have hcal : ∀ x : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)),
      (⨆ (z : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)))
        (_ : Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)) z = x),
        ((A_gen z + (0 : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)) → ℝ) z : ℝ) :
          WithBot ℝ)) =
        ((Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 3)) A_gen +
          (0 : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)) → ℝ) x : ℝ) :
          WithBot ℝ) := by
    intro x
    rw [hm_gen]
    have hbdd :
        BddAbove (Set.range fun z : Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 3)) ↦
          ⨆ (_ : Dynamics.oneSidedMarkovShift (Dynamics.FullRel (Fin 3)) z = x),
            ((A_gen z + 0 : ℝ) : WithBot ℝ)) :=
      ⟨(5 : WithBot ℝ), by
        rintro _ ⟨z, rfl⟩
        refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
        dsimp [A_gen]; linarith [twoSubshiftWitnessPotential_nonpos z]⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le' fun z ↦ ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
      dsimp [A_gen]; linarith [twoSubshiftWitnessPotential_nonpos z]
    · let htriv : Dynamics.FullRel (Fin 3) (0 : Fin 3) (x.1 0) := trivial
      let z0 := Dynamics.oneSidedMarkovCons (0 : Fin 3) x htriv
      have hz0_eq : z0.1 0 = 0 := Dynamics.oneSidedMarkovCons_val_zero _ _ htriv
      refine (le_ciSup hbdd z0).trans' ?_
      rw [ciSup_pos (shift_oneSidedMarkovCons (0 : Fin 3) x htriv)]
      simp only [A_gen, twoSubshiftWitnessPotential_apply, hz0_eq, Pi.zero_apply, add_zero]
      rw [ite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
      exact WithBot.coe_le_coe.mpr (by norm_num)
  have hne : ∃ x, Dynamics.calibratedPotential (Dynamics.FullRel (Fin 3)) A_gen 0
      (Dynamics.maxErgodicAverage (Dynamics.FullRel (Fin 3)) A_gen) x ≠ 0 := by
    refine ⟨Dynamics.constOneSidedFull 2, ?_⟩
    rw [Dynamics.calibratedPotential_apply, hm_gen]
    simp [A_gen, twoSubshiftWitnessPotential_apply]
  exact ⟨hA_hol, hm_gen, hne,
    theoA_coboundary hprim hA_hol (Dynamics.isOneSidedHolder_zero (by norm_num)) hcal hne⟩

end NonVacuityWitness

end Papers.arxiv_2501_10932
