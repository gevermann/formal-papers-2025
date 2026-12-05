module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.SequenceMaximization

/-!
# Stopping-Bound Properties, Optimality Formula, and Algorithm 1 (`arXiv:2509.24689`)

Formalization of Section 3.1.3 of Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches for
Discrete-time Peak Computation Problems"* (`arXiv:2509.24689`), under standard Lean axioms.

## Source correspondence

- Section 3.1.3:
  - `enatToEReal`: canonical embedding $\mathbb{N}_\infty \to \overline{\mathbb{R}}$.
  - Proposition 6: positivity, floor characterization, monotonicity, and
    majorization properties of $\mathfrak{F}_u(k, h, \beta)$.
  - Proposition 7: monotonicity in $\beta$ and pointwise-minimum gain.
  - Proposition 8: lower bound $\mathbf{K}_u^s \le \lfloor \mathfrak{F}_u
    \rfloor$ and attainment at $\mathbf{K}_u^s$.
  - Theorem 2: stopping integer certificate via `stoppingBoundFuReal`.
  - Theorem 3: unconditional infimum identity for $\mathbf{K}_u^s$ and
    attainment as a minimum when $\mathrm{R}_u^s \ne \emptyset$.
  - Algorithm 1: termination, post-termination stability, and correctness
    for `algoRunSteps`.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-- Canonical embedding $\mathbb{N}_\infty \to \overline{\mathbb{R}}$ sending `⊤` to `⊤` and
`(k : ℕ)` to `((k : ℝ) : EReal)`. -/
noncomputable def enatToEReal (n : ℕ∞) : EReal :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => ((k : ℝ) : EReal)

theorem enatToEReal_def (n : ℕ∞) :
    enatToEReal n =
      match n with
      | ⊤ => ⊤
      | (k : ℕ) => ((k : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem enatToEReal_top : enatToEReal ⊤ = ⊤ := by
  rfl

@[simp, grind =]
theorem enatToEReal_coe (k : ℕ) : enatToEReal (k : ℕ∞) = ((k : ℝ) : EReal) := by
  rfl

private lemma inv_mem_Ioc_of_mem_residualRanks {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) :
    0 < omegaInv h (u k) ∧ omegaInv h (u k) ≤ 1 ∧ (0 < k → omegaInv h (u k) < 1) := by
  rw [mem_gammaPairs_iff] at hp
  rw [mem_residualRanks_iff] at hk
  have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp.2.1.1.le k, pow_le_one₀ hp.2.1.1.le hp.2.1.2.le⟩
  have h1 : u k ≤ h 1 :=
    le_trans (hp.2.2 k) ((mem_omegaUnitSet_iff.mp hp.1).2.monotoneOn hpow (by simp) hpow.2)
  refine ⟨omegaInv_pos_of_lt hp.1 hk h1, omegaInv_le_one_of_le hp.1 hk.le h1, fun hkpos ↦ ?_⟩
  have hlt1 : u k < h 1 := lt_of_le_of_lt (hp.2.2 k)
    ((mem_omegaUnitSet_iff.mp hp.1).2 hpow (by simp) (pow_lt_one₀ hp.2.1.1.le hp.2.1.2 hkpos.ne'))
  exact omegaInv_lt_one_of_lt hp.1 hk.le hlt1

private lemma le_map_one_of_gammaPairs {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) (k : ℕ) : u k ≤ h 1 := by
  have hp' := mem_gammaPairs_iff.mp hp
  have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp'.2.1.1.le k, pow_le_one₀ hp'.2.1.1.le hp'.2.1.2.le⟩
  exact le_trans (hp'.2.2 k) ((mem_omegaUnitSet_iff.mp hp'.1).2.monotoneOn hpow (by simp) hpow.2)

/-- Proposition 6(1a): on the useful branch $(h, \beta) \in \Gamma(u)$ and
$k \in \mathcal{S}(u, h)$, $\mathfrak{F}_u(k, h, \beta)$ is finite and nonnegative. -/
theorem stoppingBoundFu_eq_coe_of_mem {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) :
    stoppingBoundFu u k h β = (stoppingBoundFuReal u k h β : EReal) ∧
      0 ≤ stoppingBoundFuReal u k h β := by
  have heq : stoppingBoundFu u k h β = (stoppingBoundFuReal u k h β : EReal) := by
    rw [stoppingBoundFu_def]
    split_ifs with hcond
    · rw [stoppingBoundFuReal_apply]
    · exact absurd ⟨hp, hk⟩ hcond
  obtain ⟨hpos, hle1, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  have hnonneg : 0 ≤ stoppingBoundFuReal u k h β := by
    rw [stoppingBoundFuReal_apply]
    exact div_nonneg_of_nonpos (Real.log_nonpos hpos.le hle1) (Real.log_neg hβ.1 hβ.2).le
  exact ⟨heq, hnonneg⟩

/-- Proposition 6(1b): if $u_0 < h(1)$ (or $k > 0$), then
$0 < \mathfrak{F}_u(k, h, \beta)$. -/
theorem stoppingBoundFuReal_pos_of_lt {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h)
    (hlt : u 0 < h 1) : 0 < stoppingBoundFuReal u k h β := by
  obtain ⟨hpos, _, hlt_pos⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  have hh := (mem_gammaPairs_iff.mp hp).1
  have hres := mem_residualRanks_iff.mp hk
  have hinv_lt : omegaInv h (u k) < 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact omegaInv_lt_one_of_lt hh hres.le hlt
    · exact hlt_pos hkpos
  rw [stoppingBoundFuReal_apply]
  exact div_pos_of_neg_of_neg (Real.log_neg hpos hinv_lt) (Real.log_neg hβ.1 hβ.2)

/-- Proposition 6(1b'): if $k > 0$, then
$0 < \mathfrak{F}_u(k, h, \beta)$. -/
theorem stoppingBoundFuReal_pos_of_pos {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) (hkpos : 0 < k) :
    0 < stoppingBoundFuReal u k h β := by
  obtain ⟨hpos, _, hlt_pos⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  rw [stoppingBoundFuReal_apply]
  exact div_pos_of_neg_of_neg (Real.log_neg hpos (hlt_pos hkpos)) (Real.log_neg hβ.1 hβ.2)

/-- Proposition 6(1c): if $k = 0$ and $u_0 = h(1)$, then
$\mathfrak{F}_u(0, h, \beta) = 0$. -/
theorem stoppingBoundFuReal_zero_eq_zero {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) (h0 : u 0 = h 1) :
    stoppingBoundFuReal u 0 h β = 0 := by
  rw [stoppingBoundFuReal_apply, h0, omegaInv_map_one (mem_gammaPairs_iff.mp hp).1,
    Real.log_one, zero_div]

private lemma lt_omegaInv_iff_stoppingBoundFuReal_lt {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) (j : ℕ) :
    β ^ j < omegaInv h (u k) ↔ stoppingBoundFuReal u k h β < (j : ℝ) := by
  obtain ⟨hpos, _, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  have hden : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  rw [← Real.log_lt_log_iff (pow_pos hβ.1 j) hpos, Real.log_pow, stoppingBoundFuReal_apply]
  exact ⟨fun h ↦ (div_lt_iff_of_neg hden).mpr (by linarith),
    fun h ↦ by have := (div_lt_iff_of_neg hden).mp h; linarith⟩

/-- Proposition 6(2): $\lfloor \mathfrak{F}_u(k, h, \beta) \rfloor + 1$
equals $\min \{j \in \mathbb{N} \mid h(\beta^j) < u_k\}$ and
$\min \{j \in \mathbb{N} \mid \beta^j < h^{-1}(u_k)\}$. -/
theorem floor_stoppingBoundFuReal_add_one_eq_sInf {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) :
    ⌊stoppingBoundFuReal u k h β⌋₊ + 1 = sInf {j : ℕ | h (β ^ j) < u k} ∧
      ⌊stoppingBoundFuReal u k h β⌋₊ + 1 = sInf {j : ℕ | β ^ j < omegaInv h (u k)} := by
  have hnn : 0 ≤ stoppingBoundFuReal u k h β := (stoppingBoundFu_eq_coe_of_mem hp hk).2
  set M : ℕ := ⌊stoppingBoundFuReal u k h β⌋₊ + 1
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  have hh := (mem_gammaPairs_iff.mp hp).1
  obtain ⟨hpos, hle1, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hset2 : {j : ℕ | β ^ j < omegaInv h (u k)} = {j : ℕ | M ≤ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, lt_omegaInv_iff_stoppingBoundFuReal_lt hp hk j,
      ← Nat.floor_lt hnn]
    exact Nat.succ_le_iff
  have hset1 : {j : ℕ | h (β ^ j) < u k} = {j : ℕ | β ^ j < omegaInv h (u k)} := by
    ext j
    simp only [Set.mem_ofPred_eq]
    have hpow : β ^ j ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hβ.1.le j, pow_le_one₀ hβ.1.le hβ.2.le⟩
    have happly : h (omegaInv h (u k)) = u k :=
      (omegaInv_mem_Icc_and_apply hh ⟨(mem_residualRanks_iff.mp hk).le,
        le_map_one_of_gammaPairs hp k⟩).2
    conv_lhs => rw [← happly]
    exact (mem_omegaUnitSet_iff.mp hh).2.lt_iff_lt hpow ⟨hpos.le, hle1⟩
  have hsInf : sInf {j : ℕ | M ≤ j} = M :=
    le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨M, by simp⟩ fun _ hj ↦ hj)
  rw [hset1, hset2, hsInf]
  exact ⟨rfl, rfl⟩

/-- Proposition 6(3): $k \le \mathfrak{F}_u(k, h, \beta)$ for
$k \in \mathcal{S}(u, h)$. -/
theorem le_stoppingBoundFuReal {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) :
    (k : ℝ) ≤ stoppingBoundFuReal u k h β := by
  obtain ⟨hpos, hle1, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hp' := mem_gammaPairs_iff.mp hp
  have hβ := hp'.2.1
  have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩
  have hinv_eq := (omegaInv_mem_Icc_and_apply hp'.1
    ⟨(mem_residualRanks_iff.mp hk).le, le_map_one_of_gammaPairs hp k⟩).2
  have hinv_le : omegaInv h (u k) ≤ β ^ k := by
    have hlt := (mem_omegaUnitSet_iff.mp hp'.1).2.le_iff_le ⟨hpos.le, hle1⟩ hpow
    rw [hinv_eq] at hlt
    exact hlt.mp (hp'.2.2 k)
  have hlog : Real.log (omegaInv h (u k)) ≤ (k : ℝ) * Real.log β := by
    rw [← Real.log_pow]
    exact (Real.log_le_log_iff hpos (pow_pos hβ.1 k)).mpr hinv_le
  rw [stoppingBoundFuReal_apply, le_div_iff_of_neg (Real.log_neg hβ.1 hβ.2)]
  exact hlog

/-- Proposition 6(4): if $j > \mathfrak{F}_u(k, h, \beta)$, then
$u_j < u_k$. -/
theorem lt_of_stoppingBoundFuReal_lt {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) {j : ℕ}
    (hj : stoppingBoundFuReal u k h β < (j : ℝ)) : u j < u k := by
  have hlt_inv := (lt_omegaInv_iff_stoppingBoundFuReal_lt hp hk j).mpr hj
  have hp' := mem_gammaPairs_iff.mp hp
  have hh := mem_omegaUnitSet_iff.mp hp'.1
  have hβ := hp'.2.1
  have hpow : β ^ j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hβ.1.le j, pow_le_one₀ hβ.1.le hβ.2.le⟩
  obtain ⟨hpos, hle1, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have happly := (omegaInv_mem_Icc_and_apply hp'.1
    ⟨(mem_residualRanks_iff.mp hk).le, le_map_one_of_gammaPairs hp k⟩).2
  have hh_lt : h (β ^ j) < h (omegaInv h (u k)) := hh.2 hpow ⟨hpos.le, hle1⟩ hlt_inv
  rw [happly] at hh_lt
  exact lt_of_le_of_lt (hp'.2.2 j) hh_lt

/-- Integer-floor form of Proposition 6(4): if $\lfloor \mathfrak{F}_u(k, h, \beta) \rfloor < j$,
then $u_j < u_k$. -/
theorem lt_of_floor_stoppingBoundFuReal_lt {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {k : ℕ} (hk : k ∈ residualRanks u h) {j : ℕ}
    (hj : ⌊stoppingBoundFuReal u k h β⌋₊ < j) : u j < u k :=
  lt_of_stoppingBoundFuReal_lt hp hk
    ((Nat.floor_lt (stoppingBoundFu_eq_coe_of_mem hp hk).2).mp hj)

/-- Proposition 6(5): for $j, k \in \mathcal{S}(u, h)$ with $u_j \le u_k$,
$\mathfrak{F}_u(k, h, \beta) \le \mathfrak{F}_u(j, h, \beta)$. -/
theorem stoppingBoundFuReal_antitone_on_residualRanks {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) {j k : ℕ} (hj : j ∈ residualRanks u h)
    (hk : k ∈ residualRanks u h) (hle : u j ≤ u k) :
    stoppingBoundFuReal u k h β ≤ stoppingBoundFuReal u j h β := by
  have hp' := mem_gammaPairs_iff.mp hp
  have hβ := hp'.2.1
  obtain ⟨hposj, _, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hj
  obtain ⟨hposk, _, _⟩ := inv_mem_Ioc_of_mem_residualRanks hp hk
  have hinv_le : omegaInv h (u j) ≤ omegaInv h (u k) :=
    (omegaInv_strictMonoOn hp'.1).monotoneOn
      ⟨(mem_residualRanks_iff.mp hj).le, le_map_one_of_gammaPairs hp j⟩
      ⟨(mem_residualRanks_iff.mp hk).le, le_map_one_of_gammaPairs hp k⟩ hle
  have hlog : Real.log (omegaInv h (u j)) ≤ Real.log (omegaInv h (u k)) :=
    (Real.log_le_log_iff hposj hposk).mpr hinv_le
  have hden : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  rw [stoppingBoundFuReal_apply, stoppingBoundFuReal_apply, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hlog (inv_nonpos.mpr hden.le)

/-- Proposition 7(1): for $\beta, \beta' \in \Gamma_{\mathrm{sc}}(u, h)$
with $\beta \le \beta'$ and $k \in \mathcal{S}(u, h)$,
$\mathfrak{F}_u(k, h, \beta) \le \mathfrak{F}_u(k, h, \beta')$. -/
theorem stoppingBoundFu_mono_scale {u : ℕ → ℝ} {h : ℝ → ℝ} {k : ℕ} {β β' : ℝ}
    (hk : k ∈ residualRanks u h) (hβ : β ∈ gammaScales u h) (hβ' : β' ∈ gammaScales u h)
    (hle : β ≤ β') :
    stoppingBoundFu u k h β ≤ stoppingBoundFu u k h β' := by
  rw [mem_gammaScales_iff] at hβ hβ'
  rw [(stoppingBoundFu_eq_coe_of_mem hβ hk).1, (stoppingBoundFu_eq_coe_of_mem hβ' hk).1,
    EReal.coe_le_coe_iff, stoppingBoundFuReal_apply, stoppingBoundFuReal_apply]
  obtain ⟨hpos, hle1, _⟩ := inv_mem_Ioc_of_mem_residualRanks hβ hk
  have hβ_ioo := (mem_gammaPairs_iff.mp hβ).2.1
  have hβ'_ioo := (mem_gammaPairs_iff.mp hβ').2.1
  have hnum : Real.log (omegaInv h (u k)) ≤ 0 := Real.log_nonpos hpos.le hle1
  have hlog_le : Real.log β ≤ Real.log β' := (Real.log_le_log_iff hβ_ioo.1 hβ'_ioo.1).mpr hle
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ_ioo.1 hβ_ioo.2
  have hlog'_neg : Real.log β' < 0 := Real.log_neg hβ'_ioo.1 hβ'_ioo.2
  rw [le_div_iff_of_neg hlog'_neg]
  calc
    Real.log (omegaInv h (u k)) = (Real.log (omegaInv h (u k)) / Real.log β) * Real.log β :=
      (div_mul_cancel₀ _ hlog_neg.ne).symm
    _ ≤ (Real.log (omegaInv h (u k)) / Real.log β) * Real.log β' :=
      mul_le_mul_of_nonneg_left hlog_le (div_nonneg_of_nonpos hnum hlog_neg.le)

/-- Proposition 7(2): taking pointwise minimum of functions
$g, h \in \Gamma_{\mathrm{fun}}(u)$ reduces `stoppingBoundFu`. -/
theorem stoppingBoundFu_min_le {u : ℕ → ℝ} {g h : ℝ → ℝ} {k : ℕ} {β : ℝ}
    (hg : g ∈ gammaFuns u) (hh : h ∈ gammaFuns u)
    (hk : k ∈ residualRanks u (fun s ↦ min (g s) (h s)))
    (hβ : β ∈ gammaScales u (fun s ↦ min (g s) (h s))) :
    stoppingBoundFu u k (fun s ↦ min (g s) (h s)) β ≤
      min (stoppingBoundFu u k g β) (stoppingBoundFu u k h β) := by
  set m : ℝ → ℝ := fun s ↦ min (g s) (h s)
  rw [mem_gammaScales_iff] at hβ
  obtain ⟨_, _, hgp⟩ := mem_gammaFuns_iff.mp hg
  obtain ⟨_, _, hhp⟩ := mem_gammaFuns_iff.mp hh
  have hg_unit : g ∈ omegaUnitSet := (mem_gammaPairs_iff.mp hgp).1
  have hh_unit : h ∈ omegaUnitSet := (mem_gammaPairs_iff.mp hhp).1
  have hm_pair := mem_gammaPairs_iff.mp hβ
  have hpg : (g, β) ∈ gammaPairs u := mem_gammaPairs_iff.mpr
    ⟨hg_unit, hm_pair.2.1, fun n ↦ le_trans (hm_pair.2.2 n) (min_le_left _ _)⟩
  have hph : (h, β) ∈ gammaPairs u := mem_gammaPairs_iff.mpr
    ⟨hh_unit, hm_pair.2.1, fun n ↦ le_trans (hm_pair.2.2 n) (min_le_right _ _)⟩
  have hkm := mem_residualRanks_iff.mp hk
  have haux : ∀ {f : ℝ → ℝ}, f ∈ omegaUnitSet → (f, β) ∈ gammaPairs u →
      (∀ s : ℝ, m s ≤ f s) → stoppingBoundFu u k m β ≤ stoppingBoundFu u k f β := by
    intro f hf_unit hpf hmle
    by_cases hkf : k ∈ residualRanks u f
    · rw [(stoppingBoundFu_eq_coe_of_mem hβ hk).1, (stoppingBoundFu_eq_coe_of_mem hpf hkf).1,
        EReal.coe_le_coe_iff, stoppingBoundFuReal_apply, stoppingBoundFuReal_apply]
      obtain ⟨hpos_m, hle1_m, _⟩ := inv_mem_Ioc_of_mem_residualRanks hβ hk
      obtain ⟨hpos_f, hle1_f, _⟩ := inv_mem_Ioc_of_mem_residualRanks hpf hkf
      have hm_apply := (omegaInv_mem_Icc_and_apply hm_pair.1
        ⟨hkm.le, le_map_one_of_gammaPairs hβ k⟩).2
      have hf_apply := (omegaInv_mem_Icc_and_apply hf_unit
        ⟨(mem_residualRanks_iff.mp hkf).le, le_map_one_of_gammaPairs hpf k⟩).2
      have hinv_le : omegaInv f (u k) ≤ omegaInv m (u k) := by
        rw [← (mem_omegaUnitSet_iff.mp hf_unit).2.le_iff_le ⟨hpos_f.le, hle1_f⟩ ⟨hpos_m.le, hle1_m⟩,
          hf_apply]
        calc
          u k = m (omegaInv m (u k)) := hm_apply.symm
          _ ≤ f (omegaInv m (u k)) := hmle _
      have hlog_le : Real.log (omegaInv f (u k)) ≤ Real.log (omegaInv m (u k)) :=
        (Real.log_le_log_iff hpos_f hpos_m).mpr hinv_le
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hlog_le
        (inv_nonpos.mpr (Real.log_neg hm_pair.2.1.1 hm_pair.2.1.2).le)
    · have htop : stoppingBoundFu u k f β = ⊤ := by
        rw [stoppingBoundFu_def]
        split_ifs with h'
        · exact absurd h'.2 hkf
        · rfl
      rw [htop]
      exact le_top
  exact le_min (haux hg_unit hpg fun s ↦ min_le_left _ _)
    (haux hh_unit hph fun s ↦ min_le_right _ _)

/-- Proposition 8(1): for any $(h, \beta) \in \Gamma(u)$ and $j \in \mathbb{N}$,
$\mathbf{K}_u^s \le \lfloor \mathfrak{F}_u(j, h, \beta) \rfloor$. -/
theorem lastMaximizerRank_le_erealFloorNat_stoppingBoundFu {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) (j : ℕ) :
    lastMaximizerRank u ≤ erealFloorNat (stoppingBoundFu u j h β) := by
  by_cases hj : j ∈ residualRanks u h
  · have hu : u ∈ bddAboveSeqSet := gammaPairs_bddAbove hp
    have huse : IsUsefulPair u h β := isUsefulPair_iff.mpr ⟨hp, ⟨j, hj⟩⟩
    have hne : (strictTailDomRanks u).Nonempty :=
      (strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mpr
        huse.strictLimsupRanks_nonempty
    obtain ⟨K, hKeq, hKarg, _, _⟩ := exists_lastMaximizerRank_argmaxSeq hu hne
    rw [(stoppingBoundFu_eq_coe_of_mem hp hj).1, erealFloorNat_coe, hKeq, Nat.cast_le]
    by_contra hlt
    have hlt' := lt_of_floor_stoppingBoundFuReal_lt hp hj (not_le.mp hlt)
    have hle : u j ≤ u K := by rw [argmaxSeq_mem_eq_seqSup hu hKarg]; exact le_seqSup hu j
    exact hlt'.not_ge hle
  · have htop : stoppingBoundFu u j h β = ⊤ := by
      rw [stoppingBoundFu_def]
      split_ifs with h'
      · exact absurd h'.2 hj
      · rfl
    rw [htop, erealFloorNat_top]
    exact le_top

/-- Proposition 8(2): if $(h, \beta) \in \Gamma(u)$ is useful for $u$ and
$\mathbf{K}_u^s = K \in \mathbb{N}$, then $K \in \mathcal{S}(u, h)$ and
$\mathfrak{F}_u(K, h, \beta) = \inf_{k \in \mathcal{S}(u, h)} \mathfrak{F}_u(k, h, \beta)$. -/
theorem stoppingBoundFu_lastMaximizerRank_eq_iInf {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (huse : IsUsefulPair u h β) {K : ℕ} (hK : lastMaximizerRank u = (K : ℕ∞)) :
    K ∈ residualRanks u h ∧
      stoppingBoundFu u K h β = ⨅ k : residualRanks u h, stoppingBoundFu u k.1 h β := by
  have hu := huse.bddAbove
  have hne : (strictTailDomRanks u).Nonempty := (lastMaximizerRank_lt_top_iff u).mp
    (by rw [hK]; exact WithTop.coe_lt_top K)
  obtain ⟨K', hK', hKarg, _, _⟩ := exists_lastMaximizerRank_argmaxSeq hu hne
  rw [hK] at hK'
  obtain rfl := WithTop.coe_injective hK'
  have hp := (isUsefulPair_iff.mp huse).1
  obtain ⟨k₀, hk₀⟩ := (isUsefulPair_iff.mp huse).2
  have hKres : K ∈ residualRanks u h := by
    rw [mem_residualRanks_iff]
    have h1 := mem_residualRanks_iff.mp hk₀
    have h2 : u k₀ ≤ u K := by rw [argmaxSeq_mem_eq_seqSup hu hKarg]; exact le_seqSup hu k₀
    exact lt_of_lt_of_le h1 h2
  refine ⟨hKres, le_antisymm ?_
    (iInf_le (fun k : residualRanks u h ↦ stoppingBoundFu u k.1 h β) ⟨K, hKres⟩)⟩
  refine le_iInf fun k ↦ ?_
  rw [(stoppingBoundFu_eq_coe_of_mem hp hKres).1, (stoppingBoundFu_eq_coe_of_mem hp k.2).1,
    EReal.coe_le_coe_iff]
  have hle : u k.1 ≤ u K := by rw [argmaxSeq_mem_eq_seqSup hu hKarg]; exact le_seqSup hu k.1
  exact stoppingBoundFuReal_antitone_on_residualRanks hp k.2 hKres hle

/-- Theorem 2, arbitrary residual rank form: for any useful pair $(h, \beta)$
and $k \in \mathcal{S}(u, h)$, $\lfloor \mathfrak{F}_u(k, h, \beta) \rfloor$ is a stopping
integer for $u$. -/
theorem isSeqStoppingInteger_floor_stoppingBoundFu {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (huse : IsUsefulPair u h β) {k : ℕ} (hk : k ∈ residualRanks u h) :
    IsSeqStoppingInteger u ⌊stoppingBoundFuReal u k h β⌋₊ := by
  have hu := huse.bddAbove
  have hne : (strictTailDomRanks u).Nonempty :=
    (strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mpr
      huse.strictLimsupRanks_nonempty
  obtain ⟨K, hKeq, hKarg, _, _⟩ := exists_lastMaximizerRank_argmaxSeq hu hne
  have hp := (isUsefulPair_iff.mp huse).1
  have hle := lastMaximizerRank_le_erealFloorNat_stoppingBoundFu hp k
  rw [hKeq, (stoppingBoundFu_eq_coe_of_mem hp hk).1, erealFloorNat_coe, Nat.cast_le] at hle
  exact isSeqStoppingInteger_of_argmaxSeq_le hu hKarg hle

/-- Theorem 2: for any useful pair $(h, \beta)$ and $\mathbf{K}_u^s = K$,
$\lfloor \mathfrak{F}_u(K, h, \beta) \rfloor$ is a stopping integer for $u$. -/
theorem isSeqStoppingInteger_floor_stoppingBoundFu_lastMaximizerRank {u : ℕ → ℝ} {h : ℝ → ℝ}
    {β : ℝ} (huse : IsUsefulPair u h β) {K : ℕ} (hK : lastMaximizerRank u = (K : ℕ∞)) :
    IsSeqStoppingInteger u ⌊stoppingBoundFuReal u K h β⌋₊ :=
  isSeqStoppingInteger_floor_stoppingBoundFu huse
    (stoppingBoundFu_lastMaximizerRank_eq_iInf huse hK).1

/-- Theorem 3 (`\label{formulaopt}`, first equality): unconditionally for all
$u : \mathbb{N} \to \mathbb{R}$,
$\mathbf{K}_u^s = \inf_{(h, \beta) \in \Gamma(u)} \inf_{k \in \mathcal{S}(u, h)}
\mathfrak{F}_u(k, h, \beta)$. -/
theorem enatToEReal_lastMaximizerRank_eq_iInf (u : ℕ → ℝ) :
    enatToEReal (lastMaximizerRank u) =
      ⨅ p : gammaPairs u, ⨅ k : residualRanks u p.1.1, stoppingBoundFu u k.1 p.1.1 p.1.2 := by
  by_cases hu : u ∈ bddAboveSeqSet
  · by_cases hr : (strictLimsupRanks u).Nonempty
    · have hne : (strictTailDomRanks u).Nonempty :=
        (strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mpr hr
      obtain ⟨K, hKeq, _⟩ := exists_lastMaximizerRank_eq_of_nonempty hne
      rw [hKeq, enatToEReal_coe]
      apply le_antisymm
      · refine le_iInf fun p ↦ le_iInf fun k ↦ ?_
        have hle := lastMaximizerRank_le_erealFloorNat_stoppingBoundFu p.2 k.1
        rw [hKeq, (stoppingBoundFu_eq_coe_of_mem p.2 k.2).1, erealFloorNat_coe,
          Nat.cast_le] at hle
        rw [(stoppingBoundFu_eq_coe_of_mem p.2 k.2).1, EReal.coe_le_coe_iff]
        exact le_trans (Nat.cast_le.mpr hle)
          (Nat.floor_le (stoppingBoundFu_eq_coe_of_mem p.2 k.2).2)
      · obtain ⟨h, β, K', huse, hK', hKatt⟩ := exists_usefulPair_attaining_lastMaximizerRank hu hr
        rw [hKeq] at hK'
        obtain rfl := WithTop.coe_injective hK'
        have hKres := (stoppingBoundFu_lastMaximizerRank_eq_iInf huse hKeq).1
        have hp := (isUsefulPair_iff.mp huse).1
        refine le_trans (iInf_le _ ⟨(h, β), hp⟩) (le_trans (iInf_le _ ⟨K, hKres⟩) ?_)
        rw [(stoppingBoundFu_eq_coe_of_mem hp hKres).1, EReal.coe_le_coe_iff,
          stoppingBoundFuReal_apply, hKatt]
        have hβ := (mem_gammaPairs_iff.mp hp).2.1
        have hh := (mem_gammaPairs_iff.mp hp).1
        have hpow : β ^ K ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨pow_nonneg hβ.1.le K, pow_le_one₀ hβ.1.le hβ.2.le⟩
        rw [omegaInv_apply_eq_self hh hpow, Real.log_pow,
          mul_div_cancel_right₀ _ (Real.log_neg hβ.1 hβ.2).ne]
    · have hemp : strictTailDomRanks u = ∅ := by
        rw [← Set.not_nonempty_iff_eq_empty]
        exact fun hne ↦ hr ((strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mp hne)
      have hKtop : lastMaximizerRank u = ⊤ := by
        by_contra hne
        exact absurd ((lastMaximizerRank_lt_top_iff u).mp (lt_top_iff_ne_top.mpr hne))
          (by rw [hemp]; exact Set.not_nonempty_empty)
      rw [hKtop, enatToEReal_top]
      symm
      rw [iInf_eq_top]
      intro p
      rw [iInf_eq_top]
      intro k
      have huse : IsUsefulFun u p.1.1 := by
        rw [isUsefulFun_iff, mem_gammaFuns_iff]
        exact ⟨⟨p.1.2, (mem_gammaPairs_iff.mp p.2).2.1, p.2⟩, ⟨k.1, k.2⟩⟩
      exact absurd (strictLimsupRanks_nonempty_of_isUsefulFun huse) hr
  · have hKtop : lastMaximizerRank u = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := (lastMaximizerRank_lt_top_iff u).mp (lt_top_iff_ne_top.mpr hne)
      rw [mem_strictTailDomRanks_iff] at hk
      have htop : tailSupEReal u k ≠ ⊤ :=
        (lt_of_lt_of_le hk (EReal.coe_lt_top (prefixMax u k)).le).ne
      set m : ℝ := (tailSupEReal u k).toReal
      have hm : (m : EReal) = tailSupEReal u k :=
        EReal.coe_toReal htop (bot_lt_tailSupEReal u k).ne'
      refine hu ?_
      rw [mem_bddAboveSeqSet_iff]
      refine ⟨max (prefixMax u k) m, fun _ ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn]
      rcases le_or_gt n k with hnk | hkn
      · exact le_max_of_le_left (le_prefixMax u hnk)
      · have hle := coe_le_tailSupEReal u hkn
        rw [← hm, EReal.coe_le_coe_iff] at hle
        exact le_max_of_le_right hle
    rw [hKtop, enatToEReal_top]
    symm
    rw [iInf_eq_top]
    intro p
    exact absurd ((mem_bddAboveSeqSet_iff_gammaPairs_nonempty u).mpr ⟨p.1, p.2⟩) hu

/-- Theorem 3 (`\label{formulaopt}`, second equality): in terms of `stoppingBoundFuReal`. -/
theorem enatToEReal_lastMaximizerRank_eq_iInf_real (u : ℕ → ℝ) :
    enatToEReal (lastMaximizerRank u) =
      ⨅ p : gammaPairs u, ⨅ k : residualRanks u p.1.1,
        (stoppingBoundFuReal u k.1 p.1.1 p.1.2 : EReal) := by
  rw [enatToEReal_lastMaximizerRank_eq_iInf u]
  exact iInf_congr fun p ↦ iInf_congr fun k ↦ (stoppingBoundFu_eq_coe_of_mem p.2 k.2).1

/-- Theorem 3, attainment as a minimum when
$\mathrm{R}_u^s \ne \emptyset$. -/
theorem exists_min_attaining_lastMaximizerRank {u : ℕ → ℝ} (hr : (strictLimsupRanks u).Nonempty) :
    ∃ (h : ℝ → ℝ) (β : ℝ) (K : ℕ),
      (h, β) ∈ gammaPairs u ∧ K ∈ residualRanks u h ∧
      lastMaximizerRank u = (K : ℕ∞) ∧
      stoppingBoundFu u K h β = enatToEReal (lastMaximizerRank u) := by
  have hu : u ∈ bddAboveSeqSet := by
    obtain ⟨k, hk⟩ := hr
    rw [mem_strictLimsupRanks_iff] at hk
    exact (mem_bddAboveSeqSet_iff_seqLimsup_lt_top u).mpr
      (lt_trans hk (EReal.coe_lt_top (u k)))
  obtain ⟨h, β, K, huse, hKeq, hKatt⟩ := exists_usefulPair_attaining_lastMaximizerRank hu hr
  have hp := (isUsefulPair_iff.mp huse).1
  have hKres := (stoppingBoundFu_lastMaximizerRank_eq_iInf huse hKeq).1
  refine ⟨h, β, K, hp, hKres, hKeq, ?_⟩
  rw [(stoppingBoundFu_eq_coe_of_mem hp hKres).1, hKeq, enatToEReal_coe,
    stoppingBoundFuReal_apply, hKatt]
  have hβ := (mem_gammaPairs_iff.mp hp).2.1
  have hh := (mem_gammaPairs_iff.mp hp).1
  have hpow : β ^ K ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hβ.1.le K, pow_le_one₀ hβ.1.le hβ.2.le⟩
  rw [omegaInv_apply_eq_self hh hpow, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_neg hβ.1 hβ.2).ne]

private def AlgoInv (u : ℕ → ℝ) (h : ℝ → ℝ) (β : ℝ) (n : ℕ) (s : AlgoState) : Prop :=
  (s = { stopK := ⊤, uMax := ⊥, kMax := 0 } ∧ ∀ j < n, j ∉ residualRanks u h) ∨
    (s.kMax < n ∧ s.kMax ∈ residualRanks u h ∧
      s.uMax = (u s.kMax : EReal) ∧
      s.stopK = (⌊stoppingBoundFuReal u s.kMax h β⌋₊ : ℕ∞) ∧
      (∀ j < s.kMax, u j < u s.kMax) ∧
      (∀ j < n, u j ≤ u s.kMax))

private lemma algoInv_runSteps {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (hp : (h, β) ∈ gammaPairs u)
    (n : ℕ) : AlgoInv u h β n (algoRunSteps u h β n) := by
  induction n with
  | zero =>
    left
    refine ⟨algoRunSteps_zero u h β, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    rw [algoRunSteps_succ, algoStep_def]
    rcases ih with ⟨hs, hnone⟩ | ⟨hklt, hkres, humax, hstop, hlt_prev, hle_all⟩
    · rw [hs]
      split_ifs with h1 h2
      · right
        have hn : n ∈ residualRanks u h := h2.1
        refine ⟨Nat.lt_succ_self n, hn, rfl, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rw [(stoppingBoundFu_eq_coe_of_mem hp hn).1, erealFloorNat_coe]
        · have hjnot := mem_residualRanks_iff.not.mp (hnone j hj)
          have hnmem := mem_residualRanks_iff.mp hn
          linarith
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · have hjnot := mem_residualRanks_iff.not.mp (hnone j hj')
            have hnmem := mem_residualRanks_iff.mp hn
            linarith
          · exact le_rfl
      · left
        have hn : n ∉ residualRanks u h := fun hn ↦ h2 ⟨hn, EReal.bot_lt_coe _⟩
        refine ⟨rfl, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hnone j hj'
        · exact hn
      · exact absurd le_top h1
    · classical
      by_cases hcond : (n : ℕ∞) ≤ (algoRunSteps u h β n).stopK ∧
          n ∈ residualRanks u h ∧ (algoRunSteps u h β n).uMax < (u n : EReal)
      · have heq_upd : (if (n : ℕ∞) ≤ (algoRunSteps u h β n).stopK then
            if n ∈ residualRanks u h ∧ (algoRunSteps u h β n).uMax < (u n : EReal) then
              { stopK := erealFloorNat (stoppingBoundFu u n h β)
                uMax := (u n : EReal)
                kMax := n }
            else algoRunSteps u h β n else algoRunSteps u h β n) =
            { stopK := erealFloorNat (stoppingBoundFu u n h β)
              uMax := (u n : EReal)
              kMax := n } := by
          split_ifs with h1 h2
          · rfl
          · exact absurd ⟨hcond.2.1, hcond.2.2⟩ h2
          · exact absurd hcond.1 h1
        rw [heq_upd]
        right
        have hult : u (algoRunSteps u h β n).kMax < u n := by
          have := hcond.2.2
          rwa [humax, EReal.coe_lt_coe_iff] at this
        refine ⟨Nat.lt_succ_self n, hcond.2.1, rfl, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rw [(stoppingBoundFu_eq_coe_of_mem hp hcond.2.1).1, erealFloorNat_coe]
        · exact lt_of_le_of_lt (hle_all j hj) hult
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact (hle_all j hj').trans hult.le
          · exact le_rfl
      · have heq_st : (if (n : ℕ∞) ≤ (algoRunSteps u h β n).stopK then
            if n ∈ residualRanks u h ∧ (algoRunSteps u h β n).uMax < (u n : EReal) then
              { stopK := erealFloorNat (stoppingBoundFu u n h β)
                uMax := (u n : EReal)
                kMax := n }
            else algoRunSteps u h β n else algoRunSteps u h β n) = algoRunSteps u h β n := by
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hcond
          · rfl
          · rfl
        rw [heq_st]
        have hnle_self : u n ≤ u (algoRunSteps u h β n).kMax := by
          by_cases hnle : (n : ℕ∞) ≤ (algoRunSteps u h β n).stopK
          · by_contra hgt
            have hlt' : u (algoRunSteps u h β n).kMax < u n := not_le.mp hgt
            have hnres : n ∈ residualRanks u h := by
              rw [mem_residualRanks_iff]
              exact lt_trans (mem_residualRanks_iff.mp hkres) hlt'
            have humax' : (algoRunSteps u h β n).uMax < (u n : EReal) := by
              rw [humax, EReal.coe_lt_coe_iff]; exact hlt'
            exact hcond ⟨hnle, hnres, humax'⟩
          · have hgt : (algoRunSteps u h β n).stopK < (n : ℕ∞) := not_le.mp hnle
            rw [hstop, Nat.cast_lt] at hgt
            exact (lt_of_floor_stoppingBoundFuReal_lt hp hkres hgt).le
        right
        refine ⟨Nat.lt_succ_of_lt hklt, hkres, humax, hstop, hlt_prev, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hle_all j hj'
        · exact hnle_self

private lemma algoRunSteps_stopK_antitone {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : (h, β) ∈ gammaPairs u) :
    Antitone (fun n ↦ (algoRunSteps u h β n).stopK) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have ih := algoInv_runSteps hp n
  rw [algoRunSteps_succ, algoStep_def]
  rcases ih with ⟨hs, _⟩ | ⟨_, hkres, humax, hstop, _, _⟩
  · rw [hs]
    split_ifs <;> exact le_top
  · split_ifs with h1 h2
    · have hult : u (algoRunSteps u h β n).kMax < u n := by
        have := h2.2
        rwa [humax, EReal.coe_lt_coe_iff] at this
      have hfu := stoppingBoundFuReal_antitone_on_residualRanks hp hkres h2.1 hult.le
      change erealFloorNat (stoppingBoundFu u n h β) ≤ (algoRunSteps u h β n).stopK
      rw [(stoppingBoundFu_eq_coe_of_mem hp h2.1).1, erealFloorNat_coe, hstop, Nat.cast_le]
      exact Nat.floor_mono hfu
    · exact le_rfl
    · exact le_rfl

/-- Algorithm 1 termination: for any useful pair $(h, \beta)$, there is a
step $n \in \mathbb{N}$ where $K < n$, exiting the `while` loop. -/
theorem algoRunSteps_terminates {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (huse : IsUsefulPair u h β) :
    ∃ n : ℕ, (algoRunSteps u h β n).stopK < (n : ℕ∞) := by
  have hp := (isUsefulPair_iff.mp huse).1
  obtain ⟨k₀, hk₀⟩ := (isUsefulPair_iff.mp huse).2
  rcases algoInv_runSteps hp (k₀ + 1) with ⟨_, hnone⟩ | ⟨_, _, _, hstop, _, _⟩
  · exact absurd hk₀ (hnone k₀ (Nat.lt_succ_self k₀))
  · set M := ⌊stoppingBoundFuReal u (algoRunSteps u h β (k₀ + 1)).kMax h β⌋₊
    rcases le_or_gt (M + 1) (k₀ + 1) with hle | hlt
    · refine ⟨k₀ + 1, ?_⟩
      rw [hstop, Nat.cast_lt]
      exact Nat.lt_of_succ_le hle
    · refine ⟨M + 1, ?_⟩
      calc
        (algoRunSteps u h β (M + 1)).stopK ≤ (algoRunSteps u h β (k₀ + 1)).stopK :=
          algoRunSteps_stopK_antitone hp hlt.le
        _ = (M : ℕ∞) := hstop
        _ < ((M + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self M)

/-- Algorithm 1 post-termination stability: once $K < n$, the state does
not change for any $m \ge n$. -/
theorem algoRunSteps_stable {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (hp : (h, β) ∈ gammaPairs u)
    {n : ℕ} (hstop : (algoRunSteps u h β n).stopK < (n : ℕ∞)) :
    ∀ m : ℕ, n ≤ m → algoRunSteps u h β m = algoRunSteps u h β n := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, algoRunSteps_succ, algoStep_def]
    have hlt : (algoRunSteps u h β (n + d)).stopK < ((n + d : ℕ) : ℕ∞) := by
      calc
        (algoRunSteps u h β (n + d)).stopK ≤ (algoRunSteps u h β n).stopK :=
          algoRunSteps_stopK_antitone hp (Nat.le_add_right n d)
        _ < (n : ℕ∞) := hstop
        _ ≤ ((n + d : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.le_add_right n d)
    rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hlt.not_ge)]
    exact ih (Nat.le_add_right n d)

/-- Algorithm 1 correctness: at any terminating step $K < n$,
`uMax` equals `seqSup u` and `kMax` equals $\min \mathrm{Argmax}(u)$. -/
theorem algoRunSteps_correct {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (huse : IsUsefulPair u h β)
    {n : ℕ} (hstop_lt : (algoRunSteps u h β n).stopK < (n : ℕ∞)) :
    (algoRunSteps u h β n).uMax = (seqSup u : EReal) ∧
      (algoRunSteps u h β n).kMax = sInf (argmaxSeq u) ∧
      (algoRunSteps u h β n).kMax ∈ argmaxSeq u := by
  have hp := (isUsefulPair_iff.mp huse).1
  have hu := huse.bddAbove
  rcases algoInv_runSteps hp n with ⟨hs, _⟩ | ⟨_, hkres, humax, hstop, hlt_prev, hle_all⟩
  · rw [hs] at hstop_lt
    exact absurd hstop_lt (not_lt_of_ge le_top)
  · have hfloor_lt : ⌊stoppingBoundFuReal u (algoRunSteps u h β n).kMax h β⌋₊ < n := by
      rw [hstop, Nat.cast_lt] at hstop_lt
      exact hstop_lt
    have hmax_all : ∀ j : ℕ, u j ≤ u (algoRunSteps u h β n).kMax := by
      intro j
      rcases lt_or_ge j n with hjn | hnj
      · exact hle_all j hjn
      · exact (lt_of_floor_stoppingBoundFuReal_lt hp hkres (lt_of_lt_of_le hfloor_lt hnj)).le
    have hsup_eq : u (algoRunSteps u h β n).kMax = seqSup u :=
      le_antisymm (le_seqSup hu _) ((seqSup_le_iff hu).mpr hmax_all)
    have hk_arg : (algoRunSteps u h β n).kMax ∈ argmaxSeq u := by
      rw [mem_argmaxSeq_iff, ← coe_seqSup_eq_seqSupEReal hu, hsup_eq]
    have hk_min : (algoRunSteps u h β n).kMax = sInf (argmaxSeq u) := by
      apply le_antisymm _ (Nat.sInf_le hk_arg)
      refine le_csInf ⟨_, hk_arg⟩ fun j hj ↦ ?_
      by_contra hlt
      have hlt' := hlt_prev j (not_le.mp hlt)
      rw [argmaxSeq_mem_eq_seqSup hu hj, hsup_eq] at hlt'
      exact lt_irrefl _ hlt'
    exact ⟨by rw [humax, hsup_eq], hk_min, hk_arg⟩

end Papers.arxiv_2509_24689
