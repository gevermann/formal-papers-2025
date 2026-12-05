module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Reza Deylam Salehi, Vijith Kumar
   Kizhakke Purakkal, Derya Malak, "Non-Linear Function Computation Broadcast", arXiv:2502.13688
   (v1), https://arxiv.org/abs/2502.13688v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13688.Achievability
public import Papers.arxiv_2502_13688.CharacteristicGraph

/-!
# Achievability and Converse Rate Bounds for $K$-User Computation Broadcast

This module formalizes Section IV of Deylam Salehi, Kizhakke Purakkal,
and Malak, *Non-Linear Function Computation Broadcast* (`arXiv:2502.13688v1`):

1. **Achievable rate $R_{\mathrm{ach}}$, converse rate $R_{\mathrm{con}}$, and operational
   achievability**: achievable and converse rate functionals (`\label{theo-inner-and-outer}`,
   Eqs. 9–10), operational achievability of every $R > R_{\mathrm{ach}}$
   (`BroadcastModel.isAchievableRate_of_achievableRate_lt`), deterministic MIS upper bound (Eq. 5),
   compress-and-bin reduction (Eq. 11), and the exact single-letter equality
   $R_{\mathrm{ach}} = R_{\mathrm{con}}$.
2. **Single-letter and $n$-block converse chains**: single-letter converse, $n$-variable chain
   rule, auxiliary variable $U_{i,t} = (M, X_{[N]}^{t-1}, \mathcal{S}_{i,t+1}^n)$, Step (d)
   identity $I_q(X_{[N],t}; M \mid X_{[N]}^{t-1}, \mathcal{S}_i^n) =
   I_q(X_{[N],t}; U_{i,t} \mid \mathcal{S}_{i,t})$, single-coordinate demand recovery
   $H_q(f_{i,t} \mid U_{i,t}, \mathcal{S}_{i,t}) = 0$, and the repaired per-user $n$-block
   converse $\max_{i \in K} R_i^{\mathrm{p2p}} \le H_q(M) / n$.
3. **Joint demand converse bound (Proposition 1)**:
   unconditioned recovery implies $H_q(f'_1, \dots, f'_K) \le H_q(M)$ (Eqs. 12–15), plus
   side-information-conditioned bounds $H_q(f_i \mid \mathcal{S}_i) \le H_q(M)$ and
   $H_q(f_{[K]} \mid \mathcal{S}_{[K]}) \le H_q(M)$. Note that Eq. (13) does not follow from
   Eq. (1) in general; see `README.md#formalization-notes` and `Example1.lean` / `Example2.lean`.
4. **Genie-aided lower bound (Proposition 2, Eq. 16)**:
   single-letter bound $\sum_{i=1}^K H_q(f_i \mid \mathcal{S}_{[i]}, f_{[i-1]}) \le H_q(M)$ under
   any user ordering $\sigma \in \mathfrak{S}_K$, $n$-block additivity, and normalized $n$-block
   converse $R_{\mathrm{Genie}}(\sigma) \le H_q(M) / n$.

## Main declarations

- `Papers.arxiv_2502_13688.condMutualInfoBase_comp_middle_le`,
  `Papers.arxiv_2502_13688.mutualInfoBase_sub_comp_eq_condMutualInfoBase`
- `Papers.arxiv_2502_13688.BroadcastModel.achievableRate`,
  `Papers.arxiv_2502_13688.BroadcastModel.isAchievableRate_of_achievableRate_lt`,
  `Papers.arxiv_2502_13688.BroadcastModel.converseRate`,
  `Papers.arxiv_2502_13688.BroadcastModel.achievableRate_le_converseRateOn`,
  `Papers.arxiv_2502_13688.BroadcastModel.achievableRate_eq_converseRate`
- `Papers.arxiv_2502_13688.condMutualInfoBase_pi_eq_sum`,
  `Papers.arxiv_2502_13688.BroadcastModel.condEntropyBase_demand_auxU_eq_zero`,
  `Papers.arxiv_2502_13688.BroadcastModel.block_condMutualInfoBase_eq_auxU`,
  `Papers.arxiv_2502_13688.BroadcastModel.userPointToPointRate_le_block_entropyBase_div`,
  `Papers.arxiv_2502_13688.BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`
- `Papers.arxiv_2502_13688.entropyBase_pi_le_of_condEntropyBase_eq_zero`,
  `Papers.arxiv_2502_13688.BroadcastModel.condEntropyBase_jointDemand_le_entropyBase`
- `Papers.arxiv_2502_13688.BroadcastModel.genieRate`,
  `Papers.arxiv_2502_13688.BroadcastModel.genieRatePerm_le_entropyBase`,
  `Papers.arxiv_2502_13688.BroadcastModel.block_genieRate_eq_mul`,
  `Papers.arxiv_2502_13688.BroadcastModel.block_genieRatePerm_eq_mul`,
  `Papers.arxiv_2502_13688.BroadcastModel.genieRatePerm_le_block_entropyBase_div`

## Source correspondence

- `main_V_online.tex`, Section IV:
  - `\label{theo-inner-and-outer}`, `\label{eq-theo-inner-and-outer}` (Theorem 1, Eqs. 9–10):
    `BroadcastModel.achievableRate`, `BroadcastModel.isAchievableRate_of_achievableRate_lt`,
    `BroadcastModel.converseRate`, `BroadcastModel.converseRate_le_achievableRate`,
    `BroadcastModel.achievableRate_le_converseRateOn`,
    `BroadcastModel.achievableRate_eq_converseRate`, `condMutualInfoBase_pi_eq_sum`,
    `BroadcastModel.condEntropyBase_demand_auxU_eq_zero`,
    `BroadcastModel.block_condMutualInfoBase_eq_auxU`,
    `BroadcastModel.userPointToPointRate_le_block_entropyBase_div`,
    `BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div`
  - `\label{eq:rate_condition}` (Eq. 11): `mutualInfoBase_sub_comp_eq_condMutualInfoBase`,
    `BroadcastModel.condMutualInfoBase_lt_of_compress_bin`,
    `BroadcastModel.achievableRate_lt_of_compress_bin`
  - `\label{prop-lower-bound-mutual-info}`, `\label{eq-prop-lower-bound-mutual-info}`
    (Proposition 1, Eqs. 12–15): `condEntropyBase_pi_eq_zero`,
    `mutualInfoBase_pi_eq_entropyBase`, `mutualInfoBase_pi_eq_sub_condEntropyBase`,
    `entropyBase_pi_eq_sub_condEntropyBase`, `entropyBase_pi_le_of_condEntropyBase_eq_zero`,
    `BroadcastModel.condEntropyBase_jointDemand_le_entropyBase`
  - `\label{prop-genie}`, `\label{eq-geini-aided-rate}` (Proposition 2, Eq. 16):
    `BroadcastModel.genieCond`, `BroadcastModel.genieRate`, `BroadcastModel.genieRatePerm`,
    `BroadcastModel.genieRate_le_entropyBase`, `BroadcastModel.genieRatePerm_le_entropyBase`,
    `BroadcastModel.block_genieRate_eq_mul`, `BroadcastModel.block_genieRatePerm_eq_mul`,
    `BroadcastModel.genieRatePerm_le_block_entropyBase_div`

## Formalization Notes

See `README.md#formalization-notes` regarding Proposition 1 Eq. (13) under Eq. (1).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory SimpleGraph

namespace Papers.arxiv_2502_13688

/-! ### 1. Pushforward and Functional Side-Information Identities -/

section InformationIdentities

variable {Ω Ω' X Y Z W : Type*}

/-- Pushforward invariance of `entropyBase` along `p.map f`. -/
@[simp] theorem entropyBase_map [Fintype X] (q : ℕ) (p : PMF Ω) (f : Ω → Ω') (U : Ω' → X) :
    entropyBase q (p.map f) U = entropyBase q p (U ∘ f) := by
  rw [entropyBase_def, entropyBase_def, PMF.map_comp]

/-- Pushforward invariance of `condEntropyBase` along `p.map f`. -/
@[simp] theorem condEntropyBase_map [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (f : Ω → Ω') (U : Ω' → X) (V : Ω' → Y) :
    condEntropyBase q (p.map f) U V = condEntropyBase q p (U ∘ f) (V ∘ f) := by
  rw [condEntropyBase_def, condEntropyBase_def, entropyBase_map, entropyBase_map]; rfl

/-- Pushforward invariance of `mutualInfoBase` along `p.map f`. -/
@[simp] theorem mutualInfoBase_map [Fintype X] [Fintype Y]
    (q : ℕ) (p : PMF Ω) (f : Ω → Ω') (U : Ω' → X) (V : Ω' → Y) :
    mutualInfoBase q (p.map f) U V = mutualInfoBase q p (U ∘ f) (V ∘ f) := by
  rw [mutualInfoBase_def, mutualInfoBase_def, entropyBase_map, condEntropyBase_map]

/-- Pushforward invariance of `condMutualInfoBase` along `p.map f`. -/
@[simp] theorem condMutualInfoBase_map [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (f : Ω → Ω') (U : Ω' → X) (V : Ω' → Y) (S : Ω' → Z) :
    condMutualInfoBase q (p.map f) U V S =
      condMutualInfoBase q p (U ∘ f) (V ∘ f) (S ∘ f) := by
  rw [condMutualInfoBase_def, condMutualInfoBase_def, condEntropyBase_map, condEntropyBase_map]
  rfl

/-- Augmenting the conditioning variable `V` with a deterministic function `h ∘ V` leaves
conditional entropy unchanged: $H_q(U \mid V, h(V)) = H_q(U \mid V)$. -/
@[simp] theorem condEntropyBase_prod_comp_right [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (h : Y → Z) :
    condEntropyBase q p U (fun ω ↦ (V ω, h (V ω))) = condEntropyBase q p U V := by
  have hinj1 : Function.Injective (fun y : Y ↦ (y, h y)) :=
    fun _ _ heq ↦ (Prod.mk.injEq .. ▸ heq).1
  have hinj2 : Function.Injective (fun xy : X × Y ↦ (xy.1, (xy.2, h xy.2))) :=
    fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Prod.ext (Prod.mk.injEq .. ▸ heq).1
      (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ heq).2).1
  rw [condEntropyBase_def, condEntropyBase_def,
    show (fun ω ↦ (V ω, h (V ω))) = (fun y ↦ (y, h y)) ∘ V from rfl,
    entropyBase_comp_of_injective q p V hinj1,
    show (fun ω ↦ (U ω, (V ω, h (V ω)))) =
      (fun xy : X × Y ↦ (xy.1, (xy.2, h xy.2))) ∘ (fun ω ↦ (U ω, V ω)) from rfl,
    entropyBase_comp_of_injective q p (fun ω ↦ (U ω, V ω)) hinj2]

/-- Post-composing the conditioning variable with an injective map preserves `condEntropyBase`. -/
theorem condEntropyBase_comp_right_of_injective [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) {g : Y → Z} (hg : Function.Injective g) :
    condEntropyBase q p U (g ∘ V) = condEntropyBase q p U V := by
  have hinj : Function.Injective (fun xy : X × Y ↦ (xy.1, g xy.2)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.injEq .. ▸ h).1 (hg (Prod.mk.injEq .. ▸ h).2)
  rw [condEntropyBase_def, condEntropyBase_def, entropyBase_comp_of_injective q p V hg,
    show (fun ω ↦ (U ω, (g ∘ V) ω)) =
      (fun xy : X × Y ↦ (xy.1, g xy.2)) ∘ (fun ω ↦ (U ω, V ω)) from rfl,
    entropyBase_comp_of_injective q p (fun ω ↦ (U ω, V ω)) hinj]

/-- Post-composing the first variable with an injective map preserves `condEntropyBase`. -/
theorem condEntropyBase_comp_left_of_injective [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) {g : X → Z} (hg : Function.Injective g) :
    condEntropyBase q p (g ∘ U) V = condEntropyBase q p U V := by
  have hinj : Function.Injective (fun xy : X × Y ↦ (g xy.1, xy.2)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hg (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  rw [condEntropyBase_def, condEntropyBase_def,
    show (fun ω ↦ ((g ∘ U) ω, V ω)) =
      (fun xy : X × Y ↦ (g xy.1, xy.2)) ∘ (fun ω ↦ (U ω, V ω)) from rfl,
    entropyBase_comp_of_injective q p (fun ω ↦ (U ω, V ω)) hinj]

/-- Post-composing the second argument of `condMutualInfoBase` with an injective map preserves
conditional mutual information. -/
theorem condMutualInfoBase_comp_middle_of_injective [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (S : Ω → Z)
    {g : Y → W} (hg : Function.Injective g) :
    condMutualInfoBase q p U (g ∘ V) S = condMutualInfoBase q p U V S := by
  have hinj : Function.Injective (fun yz : Y × Z ↦ (g yz.1, yz.2)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hg (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  rw [condMutualInfoBase_def, condMutualInfoBase_def,
    show (fun ω ↦ ((g ∘ V) ω, S ω)) =
      (fun yz : Y × Z ↦ (g yz.1, yz.2)) ∘ (fun ω ↦ (V ω, S ω)) from rfl,
    condEntropyBase_comp_right_of_injective q p U (fun ω ↦ (V ω, S ω)) hinj]

/-- Data processing inequality on the middle argument of `condMutualInfoBase`:
$I_q(U; g(V) \mid S) \le I_q(U; V \mid S)$. -/
theorem condMutualInfoBase_comp_middle_le [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (q : ℕ) (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (S : Ω → Z) (g : Y → W) :
    condMutualInfoBase q p U (g ∘ V) S ≤ condMutualInfoBase q p U V S := by
  rw [condMutualInfoBase_def, condMutualInfoBase_def]
  exact sub_le_sub_left
    (condEntropyBase_le_comp_right q p U (fun ω ↦ (V ω, S ω)) (Prod.map g id)) _

/-- **Functional side-information mutual-information identity (Proof of Theorem 1, Eq. 11)**:
$I_q(X; W) - I_q(W; s(X)) = I_q(X; W \mid s(X))$. -/
theorem mutualInfoBase_sub_comp_eq_condMutualInfoBase [Fintype X] [Fintype Y] [Fintype Z]
    (q : ℕ) (p : PMF Ω) (X_rv : Ω → X) (W_rv : Ω → Y) (s : X → Z) :
    mutualInfoBase q p X_rv W_rv - mutualInfoBase q p W_rv (s ∘ X_rv) =
      condMutualInfoBase q p X_rv W_rv (s ∘ X_rv) := by
  rw [mutualInfoBase_eq_right_sub_condEntropyBase, mutualInfoBase_def,
    condMutualInfoBase_eq_right_sub_condEntropyBase]
  have hcond :
      condEntropyBase q p W_rv (fun ω ↦ (X_rv ω, (s ∘ X_rv) ω)) =
        condEntropyBase q p W_rv X_rv :=
    condEntropyBase_prod_comp_right q p W_rv X_rv s
  linarith

/-- Coordinate marginal of an i.i.d. product PMF `PMF.pi (fun _ : Fin n ↦ p)` is `p`. -/
private theorem pmf_pi_map_eval [Finite Ω] (n : ℕ) (p : PMF Ω) (t : Fin n) :
    (PMF.pi fun _ : Fin n ↦ p).map (fun ω ↦ ω t) = p := by
  classical
  let qRest : PMF ({s : Fin n // s ≠ t} → Ω) := PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ p
  have hcomp : (fun ω : Fin n → Ω ↦ ω t) =
      Prod.fst ∘ fun ω ↦ (ω t, fun s : {s : Fin n // s ≠ t} ↦ ω s.1) := rfl
  rw [hcomp, ← PMF.map_comp, pmf_pi_map_split_coord]
  ext a
  rw [PMF.map_apply, tsum_prod']
  have hinner : ∀ x : Ω,
      (∑' r : {s : Fin n // s ≠ t} → Ω,
        @ite ℝ≥0∞ (a = (x, r).1) (Classical.propDecidable _) (p.prod qRest (x, r)) 0) =
        if a = x then p x else 0 := fun x ↦ by
    by_cases hax : a = x
    · simp only [hax, ite_true, PMF.prod_apply, ENNReal.tsum_mul_left, qRest.tsum_coe, mul_one]
    · simp [hax]
  rw [tsum_congr hinner, tsum_eq_single a]
  · simp
  · intro x hne; simp [Ne.symm hne]

end InformationIdentities

/-! ### 2. Theorem 1: Achievable Rate $R_{\mathrm{ach}}$, Converse Rate $R_{\mathrm{con}}$, and
Equality -/

section AchievableRate

variable {K X : Type*} {S Z : K → Type*}
variable [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]

/-- **Theorem 1 (`\label{theo-inner-and-outer}`, Eq. 9 `\label{eq-theo-inner-and-outer}`)**:
The set of achievable broadcast rates
$\{\max_{i \in K} I_q(X_{[N]}; W \mid \mathcal{S}_i) \mid
X_{[N]} \in W \in \Gamma(G_{\cup_{i'=1}^K f_{i'}})\}$. -/
def BroadcastModel.achievableRateSet
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] : Set ℝ :=
  {r : ℝ | ∃ P_XW : PMF (X × Finset X), B.IsValidMISChannel P_XW ∧
    r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
      condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1))}

/-- Definitional unfolding of `BroadcastModel.achievableRateSet`. -/
lemma BroadcastModel.achievableRateSet_def
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.achievableRateSet =
      {r : ℝ | ∃ P_XW : PMF (X × Finset X), B.IsValidMISChannel P_XW ∧
        r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
          condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1))} := by
  rfl

/-- Membership characterization for `BroadcastModel.achievableRateSet`. -/
@[simp, grind =] theorem BroadcastModel.mem_achievableRateSet_iff
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] {r : ℝ} :
    r ∈ B.achievableRateSet ↔
      ∃ P_XW : PMF (X × Finset X), B.IsValidMISChannel P_XW ∧
        r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
          condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1)) := by
  rfl

/-- **Theorem 1 (`\label{theo-inner-and-outer}`, Eq. 9)**:
Achievable communication rate $R_{\mathrm{ach}} = \inf (B.\mathrm{achievableRateSet})$. -/
def BroadcastModel.achievableRate
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] : ℝ :=
  sInf B.achievableRateSet

/-- Definitional unfolding of `BroadcastModel.achievableRate`. -/
lemma BroadcastModel.achievableRate_def
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.achievableRate = sInf B.achievableRateSet := by rfl

/-- Every rate in `B.achievableRateSet` is nonnegative. -/
theorem BroadcastModel.achievableRateSet_nonneg
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {r : ℝ} (hr : r ∈ B.achievableRateSet) : 0 ≤ r := by
  obtain ⟨P_XW, _, rfl⟩ := hr
  obtain ⟨i₀⟩ := ‹Nonempty K›
  exact (condMutualInfoBase_nonneg B.base P_XW Prod.fst Prod.snd
    (fun xw ↦ B.sideInfo i₀ xw.1)).trans
    (Finset.le_sup' (fun i : K ↦
      condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1))
      (Finset.mem_univ i₀))

/-- `B.achievableRateSet` is bounded below by $0$. -/
theorem BroadcastModel.achievableRateSet_bddBelow
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    BddBelow B.achievableRateSet :=
  ⟨0, fun _ hr ↦ B.achievableRateSet_nonneg hr⟩

/-- `B.achievableRateSet` is always nonempty. -/
theorem BroadcastModel.achievableRateSet_nonempty
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.achievableRateSet.Nonempty := by
  choose W hW using fun x : X ↦ exists_mem_maxIndepSetFinset_mem B.broadcastGraph x
  have hEnc : B.IsValidMISEncoding W := (B.isValidMISEncoding_iff W).mpr fun x _ ↦ hW x
  exact ⟨_, B.pmf.map fun x ↦ (x, W x), hEnc.isValidMISChannel, rfl⟩

/-- The achievable broadcast rate $R_{\mathrm{ach}}$ is nonnegative. -/
theorem BroadcastModel.achievableRate_nonneg
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    0 ≤ B.achievableRate :=
  Real.sInf_nonneg fun _ hr ↦ B.achievableRateSet_nonneg hr

/-- Any valid MIS test channel `P_XW` upper-bounds `B.achievableRate`. -/
theorem BroadcastModel.achievableRate_le_of_isValidMISChannel
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XW : PMF (X × Finset X)} (hP : B.IsValidMISChannel P_XW) :
    B.achievableRate ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
        condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1)) :=
  csInf_le B.achievableRateSet_bddBelow ⟨P_XW, hP, rfl⟩

/-- **Operational achievability of Theorem 1**:
every communication rate $R > R_{\mathrm{ach}}$ is operationally achievable on `B`. -/
theorem BroadcastModel.isAchievableRate_of_achievableRate_lt
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {R : ℝ} (hR : B.achievableRate < R) : B.IsAchievableRate R := by
  rw [BroadcastModel.achievableRate_def,
    csInf_lt_iff B.achievableRateSet_bddBelow B.achievableRateSet_nonempty] at hR
  obtain ⟨_, ⟨P_XW, hP, rfl⟩, hlt⟩ := hR
  exact B.isAchievableRate_of_isValidMISChannel hP fun i ↦
    (Finset.le_sup' (fun j : K ↦
      condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo j xw.1))
      (Finset.mem_univ i)).trans_lt hlt

end AchievableRate

section AchievableRateExtra

variable {K X : Type*} {S Z : K → Type*}

/-- Every $K$-user computation broadcast model admits a deterministic MIS encoding. -/
theorem BroadcastModel.exists_isValidMISEncoding
    [Fintype K] [Fintype X] [DecidableEq X]
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    ∃ W : X → Finset X, B.IsValidMISEncoding W := by
  choose W hW using fun x : X ↦ exists_mem_maxIndepSetFinset_mem B.broadcastGraph x
  exact ⟨W, (B.isValidMISEncoding_iff W).mpr fun x _ ↦ hW x⟩

/-- Under a deterministic encoding `W : X → U`, $I_q(X; W(X) \mid \mathcal{S}_i)$ reduces via
Equation (5) to $H_q(W(X) \mid \mathcal{S}_i)$. -/
theorem BroadcastModel.condMutualInfoBase_map_deterministic
    {U : Type*} [Fintype X] [Fintype U] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (W : X → U) (i : K) :
    condMutualInfoBase B.base (B.pmf.map fun x ↦ (x, W x))
        Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1) =
      condEntropyBase B.base B.pmf W (B.sideInfo i) := by
  rw [condMutualInfoBase_map]
  exact condMutualInfoBase_self_comp_eq_condEntropyBase B.base B.pmf id W (B.sideInfo i)

/-- **Deterministic MIS encoding rate bound (Eqs. 4–5, Theorem 1)**:
for any deterministic MIS encoding `W : X → Finset X`,
$R_{\mathrm{ach}} \le \max_{i \in K} H_q(W \mid \mathcal{S}_i)$. -/
theorem BroadcastModel.achievableRate_le_of_isValidMISEncoding
    [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {W : X → Finset X} (hW : B.IsValidMISEncoding W) :
    B.achievableRate ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
        condEntropyBase B.base B.pmf W (B.sideInfo i)) := by
  have hle := B.achievableRate_le_of_isValidMISChannel hW.isValidMISChannel
  simpa only [B.condMutualInfoBase_map_deterministic W] using hle

/-- **Compress-and-bin covering/packing rate reduction (Proof of Theorem 1, Eq. 11
`\label{eq:rate_condition}`)**: if $I_q(X_{[N]}; W) < R'$ and $R' - R < I_q(W; \mathcal{S}_i)$,
then $I_q(X_{[N]}; W \mid \mathcal{S}_i) < R$. -/
theorem BroadcastModel.condMutualInfoBase_lt_of_compress_bin
    {U : Type*} [Fintype X] [Fintype U] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (P_XW : PMF (X × U)) (i : K) {R' R : ℝ}
    (hCover : mutualInfoBase B.base P_XW Prod.fst Prod.snd < R')
    (hPack : R' - R < mutualInfoBase B.base P_XW Prod.snd (fun xw ↦ B.sideInfo i xw.1)) :
    condMutualInfoBase B.base P_XW Prod.fst Prod.snd (fun xw ↦ B.sideInfo i xw.1) < R := by
  have hid :=
    mutualInfoBase_sub_comp_eq_condMutualInfoBase B.base P_XW Prod.fst Prod.snd (B.sideInfo i)
  change R' - R < mutualInfoBase B.base P_XW Prod.snd (B.sideInfo i ∘ Prod.fst) at hPack
  change condMutualInfoBase B.base P_XW Prod.fst Prod.snd (B.sideInfo i ∘ Prod.fst) < R
  linarith

/-- **Equation (11)**: if a valid MIS test channel satisfies the
covering and simultaneous packing conditions for all users $i \in K$, then
$R_{\mathrm{ach}} < R$. -/
theorem BroadcastModel.achievableRate_lt_of_compress_bin
    [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XW : PMF (X × Finset X)} (hP : B.IsValidMISChannel P_XW) {R' R : ℝ}
    (hCover : mutualInfoBase B.base P_XW Prod.fst Prod.snd < R')
    (hPack : ∀ i : K,
      R' - R < mutualInfoBase B.base P_XW Prod.snd (fun xw ↦ B.sideInfo i xw.1)) :
    B.achievableRate < R := by
  refine (B.achievableRate_le_of_isValidMISChannel hP).trans_lt ?_
  rw [Finset.sup'_lt_iff]
  intro i _
  exact B.condMutualInfoBase_lt_of_compress_bin P_XW i hCover (hPack i)

/-- Every deterministic message satisfying `B.SatisfiesRecovery M` induces a joint distribution
satisfying `B.SatisfiesJointRecovery`. -/
theorem BroadcastModel.SatisfiesRecovery.satisfiesJointRecovery
    {U : Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U]
    {B : BroadcastModel K X S Z} {M : X → U} (hM : B.SatisfiesRecovery M) :
    B.SatisfiesJointRecovery (B.pmf.map fun x ↦ (x, M x)) := by
  rw [B.satisfiesJointRecovery_iff]
  refine ⟨by rw [PMF.map_comp, show Prod.fst ∘ (fun x : X ↦ (x, M x)) = id from rfl, PMF.map_id],
    fun i ↦ ?_⟩
  rw [condEntropyBase_map]
  exact (B.satisfiesRecovery_iff M).mp hM i

/-- Pushing a joint recovery distribution forward along an injective map on the auxiliary alphabet
preserves `B.SatisfiesJointRecovery`. -/
theorem BroadcastModel.SatisfiesJointRecovery.map_snd_of_injective
    {U U' : Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U] [Fintype U']
    {B : BroadcastModel K X S Z} {P_XU : PMF (X × U)}
    (hP : B.SatisfiesJointRecovery P_XU) {g : U → U'} (hg : Function.Injective g) :
    B.SatisfiesJointRecovery (P_XU.map fun xu ↦ (xu.1, g xu.2)) := by
  obtain ⟨hmarg, hrec⟩ := (B.satisfiesJointRecovery_iff P_XU).mp hP
  rw [B.satisfiesJointRecovery_iff]
  refine ⟨by rw [PMF.map_comp, show (Prod.fst ∘ fun xu : X × U ↦ (xu.1, g xu.2)) = Prod.fst
    from rfl, hmarg], fun i ↦ ?_⟩
  rw [condEntropyBase_map]
  have hinj : Function.Injective (fun us : U × S i ↦ (g us.1, us.2)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hg (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  change condEntropyBase B.base P_XU (fun xu ↦ B.demand i xu.1)
    ((fun us : U × S i ↦ (g us.1, us.2)) ∘ fun xu : X × U ↦ (xu.2, B.sideInfo i xu.1)) = 0
  rw [condEntropyBase_comp_right_of_injective B.base P_XU _ _ hinj]
  exact hrec i

/-- Any injective deterministic encoding `M : X → U` satisfies `B.SatisfiesRecovery M`. -/
theorem BroadcastModel.satisfiesRecovery_of_injective
    {U : Type*} [Finite X] [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) {M : X → U} (hM : Function.Injective M) :
    B.SatisfiesRecovery M := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [B.satisfiesRecovery_iff]
  intro i
  have hinj1 : Function.Injective (fun x : X ↦ (M x, B.sideInfo i x)) :=
    fun _ _ h ↦ hM (Prod.mk.injEq .. ▸ h).1
  have hinj2 : Function.Injective (fun x : X ↦ (B.demand i x, (M x, B.sideInfo i x))) :=
    fun _ _ h ↦ hinj1 (Prod.mk.injEq .. ▸ h).2
  rw [condEntropyBase_def,
    show (fun x : X ↦ (B.demand i x, (M x, B.sideInfo i x))) =
      (fun x : X ↦ (B.demand i x, (M x, B.sideInfo i x))) ∘ id from rfl,
    entropyBase_comp_of_injective B.base B.pmf id hinj2,
    show (fun x : X ↦ (M x, B.sideInfo i x)) =
      (fun x : X ↦ (M x, B.sideInfo i x)) ∘ id from rfl,
    entropyBase_comp_of_injective B.base B.pmf id hinj1, sub_self]

end AchievableRateExtra

section ConverseRate

variable {K X : Type*} {S Z : K → Type*}
variable [Fintype K] [Nonempty K] [Fintype X] [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]

/-- **Theorem 1 (`\label{theo-inner-and-outer}`, Eq. 10 `\label{eq-theo-inner-and-outer}`)**:
The set of converse rates over an auxiliary alphabet `U`. -/
def BroadcastModel.converseRateSetOn (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] :
    Set ℝ :=
  {r : ℝ | ∃ P_XU : PMF (X × U), B.SatisfiesJointRecovery P_XU ∧
    r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
      condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo i xu.1))}

/-- Definitional unfolding of `BroadcastModel.converseRateSetOn`. -/
lemma BroadcastModel.converseRateSetOn_def (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] :
    B.converseRateSetOn U =
      {r : ℝ | ∃ P_XU : PMF (X × U), B.SatisfiesJointRecovery P_XU ∧
        r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
          condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo i xu.1))} := by
  rfl

/-- Membership characterization for `BroadcastModel.converseRateSetOn`. -/
@[simp, grind =] theorem BroadcastModel.mem_converseRateSetOn_iff
    (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] {r : ℝ} :
    r ∈ B.converseRateSetOn U ↔
      ∃ P_XU : PMF (X × U), B.SatisfiesJointRecovery P_XU ∧
        r = Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
          condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo i xu.1)) := by
  rfl

/-- Converse rate $R_{\mathrm{con}}(U) = \inf (B.\mathrm{converseRateSetOn}\,U)$. -/
def BroadcastModel.converseRateOn (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] : ℝ :=
  sInf (B.converseRateSetOn U)

/-- Definitional unfolding of `BroadcastModel.converseRateOn`. -/
lemma BroadcastModel.converseRateOn_def (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] :
    B.converseRateOn U = sInf (B.converseRateSetOn U) := by rfl

/-- Canonical converse rate set over `U = Finset X`. -/
def BroadcastModel.converseRateSet (B : BroadcastModel K X S Z) : Set ℝ :=
  B.converseRateSetOn (Finset X)

/-- Definitional unfolding of `BroadcastModel.converseRateSet`. -/
lemma BroadcastModel.converseRateSet_def (B : BroadcastModel K X S Z) :
    B.converseRateSet = B.converseRateSetOn (Finset X) := by rfl

/-- **Theorem 1 (`\label{theo-inner-and-outer}`, Eq. 10)**:
Converse rate functional
$R_{\mathrm{con}} = \inf_{P_{U \mid X_{[N]}}} \max_{i \in K} I_q(X_{[N]}; U \mid \mathcal{S}_i)$. -/
def BroadcastModel.converseRate (B : BroadcastModel K X S Z) : ℝ :=
  sInf B.converseRateSet

/-- Definitional unfolding of `BroadcastModel.converseRate`. -/
lemma BroadcastModel.converseRate_def (B : BroadcastModel K X S Z) :
    B.converseRate = sInf B.converseRateSet := by rfl

/-- Every rate in `B.converseRateSetOn U` is nonnegative. -/
theorem BroadcastModel.converseRateSetOn_nonneg
    (B : BroadcastModel K X S Z) (U : Type*) [Fintype U]
    {r : ℝ} (hr : r ∈ B.converseRateSetOn U) : 0 ≤ r := by
  obtain ⟨P_XU, _, rfl⟩ := hr
  obtain ⟨i₀⟩ := ‹Nonempty K›
  exact (condMutualInfoBase_nonneg B.base P_XU Prod.fst Prod.snd
    (fun xu ↦ B.sideInfo i₀ xu.1)).trans
    (Finset.le_sup' (fun i : K ↦
      condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo i xu.1))
      (Finset.mem_univ i₀))

/-- `B.converseRateSetOn U` is bounded below by $0$. -/
theorem BroadcastModel.converseRateSetOn_bddBelow
    (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] :
    BddBelow (B.converseRateSetOn U) :=
  ⟨0, fun _ hr ↦ B.converseRateSetOn_nonneg U hr⟩

/-- `B.converseRateSet` is bounded below by $0$. -/
theorem BroadcastModel.converseRateSet_bddBelow (B : BroadcastModel K X S Z) :
    BddBelow B.converseRateSet :=
  B.converseRateSetOn_bddBelow (Finset X)

/-- `B.converseRateOn U` is nonnegative. -/
theorem BroadcastModel.converseRateOn_nonneg
    (B : BroadcastModel K X S Z) (U : Type*) [Fintype U] : 0 ≤ B.converseRateOn U :=
  Real.sInf_nonneg fun _ hr ↦ B.converseRateSetOn_nonneg U hr

/-- The converse rate $R_{\mathrm{con}}$ is nonnegative. -/
theorem BroadcastModel.converseRate_nonneg (B : BroadcastModel K X S Z) : 0 ≤ B.converseRate :=
  B.converseRateOn_nonneg (Finset X)

/-- `B.converseRateSet` is always nonempty (witnessed by $x \mapsto \{x\}$). -/
theorem BroadcastModel.converseRateSet_nonempty (B : BroadcastModel K X S Z) :
    B.converseRateSet.Nonempty := by
  have hrec : B.SatisfiesRecovery (fun x : X ↦ ({x} : Finset X)) :=
    B.satisfiesRecovery_of_injective Finset.singleton_injective
  exact ⟨_, B.pmf.map fun x ↦ (x, ({x} : Finset X)), hrec.satisfiesJointRecovery, rfl⟩

/-- Any injection `g : U → U'` embeds `B.converseRateSetOn U` into `B.converseRateSetOn U'`. -/
theorem BroadcastModel.converseRateSetOn_mono_of_injective
    {U U' : Type*} [Fintype U] [Fintype U']
    (B : BroadcastModel K X S Z) {g : U → U'} (hg : Function.Injective g) :
    B.converseRateSetOn U ⊆ B.converseRateSetOn U' := by
  rintro r ⟨P_XU, hP, rfl⟩
  refine ⟨P_XU.map fun xu ↦ (xu.1, g xu.2), hP.map_snd_of_injective hg, ?_⟩
  congr 1; funext i
  rw [condMutualInfoBase_map]
  exact (condMutualInfoBase_comp_middle_of_injective B.base P_XU Prod.fst Prod.snd
    (fun xu ↦ B.sideInfo i xu.1) hg).symm

/-- Every achievable MIS test-channel rate belongs to `B.converseRateSet`. -/
theorem BroadcastModel.achievableRateSet_subset_converseRateSet
    [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.achievableRateSet ⊆ B.converseRateSet := by
  rintro r ⟨P_XW, hP, rfl⟩
  exact ⟨P_XW, B.satisfiesJointRecovery_of_isValidMISChannel hP, rfl⟩

/-- **Theorem 1 (`\label{theo-inner-and-outer}`, Eqs. 9–10)**:
$R_{\mathrm{con}} \le R_{\mathrm{ach}}$. -/
theorem BroadcastModel.converseRate_le_achievableRate
    [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.converseRate ≤ B.achievableRate :=
  csInf_le_csInf B.converseRateSet_bddBelow B.achievableRateSet_nonempty
    B.achievableRateSet_subset_converseRateSet

/-- Every joint recovery distribution `P_XU : PMF (X × U)` upper-bounds `B.achievableRate` by
extending each independent-set support fiber to a maximal independent set of `B.broadcastGraph`
and applying conditional data processing. -/
theorem BroadcastModel.achievableRate_le_of_satisfiesJointRecovery
    {U : Type*} [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    {P_XU : PMF (X × U)} (hP : B.SatisfiesJointRecovery P_XU) :
    B.achievableRate ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
        condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo i xu.1)) := by
  classical
  let I : U → Finset X := fun u ↦ Finset.univ.filter fun x ↦ P_XU (x, u) ≠ 0
  have hInd : ∀ u : U, B.broadcastGraph.IsIndepSet (I u : Set X) := fun u ↦ by
    have hcoe : (I u : Set X) = {x : X | P_XU (x, u) ≠ 0} := by ext x; simp [I]
    rw [hcoe]
    exact B.isIndepSet_fiber_of_satisfiesJointRecovery hP u
  choose g hg using fun u : U ↦
    exists_mem_maxIndepSetFinset_of_isIndepSet B.broadcastGraph (hInd u)
  let P_XW : PMF (X × Finset X) := P_XU.map fun xu ↦ (xu.1, g xu.2)
  have hValid : B.IsValidMISChannel P_XW := by
    rw [B.isValidMISChannel_iff]
    refine ⟨?_, fun x w hne ↦ ?_⟩
    · rw [PMF.map_comp, show (Prod.fst ∘ fun xu : X × U ↦ (xu.1, g xu.2)) = Prod.fst from rfl]
      exact ((B.satisfiesJointRecovery_iff P_XU).mp hP).1
    · rw [PMF.map_apply] at hne
      have hex : ∃ xu : X × U, (x, w) = (xu.1, g xu.2) ∧ P_XU xu ≠ 0 := by
        by_contra! hall
        refine hne (tsum_eq_zero_iff.mpr fun xu ↦ ?_)
        split_ifs with heq
        · exact hall xu heq
        · rfl
      obtain ⟨⟨x', u⟩, heq, hpne⟩ := hex
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
      exact ⟨(hg u).1, (hg u).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne⟩)⟩
  refine (B.achievableRate_le_of_isValidMISChannel hValid).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  refine le_trans ?_ (Finset.le_sup' (fun j : K ↦
    condMutualInfoBase B.base P_XU Prod.fst Prod.snd (fun xu ↦ B.sideInfo j xu.1))
    (Finset.mem_univ i))
  rw [condMutualInfoBase_map]
  exact condMutualInfoBase_comp_middle_le B.base P_XU Prod.fst Prod.snd
    (fun xu ↦ B.sideInfo i xu.1) g

/-- **Single-letter converse tightness on any feasible finite alphabet `U`**:
whenever `B.converseRateSetOn U` is nonempty, $R_{\mathrm{ach}} \le R_{\mathrm{con}}(U)$. -/
theorem BroadcastModel.achievableRate_le_converseRateOn
    {U : Type*} [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)] [Fintype U]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0]
    (hNe : (B.converseRateSetOn U).Nonempty) :
    B.achievableRate ≤ B.converseRateOn U := by
  rw [BroadcastModel.converseRateOn_def]
  refine le_csInf hNe ?_
  rintro r ⟨P_XU, hP, rfl⟩
  exact B.achievableRate_le_of_satisfiesJointRecovery hP

/-- **Exact equality of the single-letter achievable and converse functionals (Theorem 1,
Eqs. 9–10)**: $R_{\mathrm{ach}} = R_{\mathrm{con}}$. -/
theorem BroadcastModel.achievableRate_eq_converseRate
    [DecidableEq X] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (Z i)]
    (B : BroadcastModel K X S Z) [DecidablePred fun x ↦ B.pmf x ≠ 0] :
    B.achievableRate = B.converseRate :=
  le_antisymm (B.achievableRate_le_converseRateOn (U := Finset X) B.converseRateSet_nonempty)
    B.converseRate_le_achievableRate

end ConverseRate

/-! ### 3. Single-Letter Converse, Chain Rule, and Step (d) Auxiliary Identity -/

section BlockConverse

variable {K X : Type*} {S Z : K → Type*}

/-- **Single-letter converse chain of Theorem 1 (steps (a)–(b))**:
$I_q(X_{[N]}; M \mid \mathcal{S}_i) = H_q(M \mid \mathcal{S}_i) \le H_q(M)$. -/
theorem BroadcastModel.condMutualInfoBase_le_entropyBase
    {μ : Type*} [Fintype X] [Fintype μ] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (M : X → μ) (i : K) :
    condMutualInfoBase B.base B.pmf id M (B.sideInfo i) ≤ entropyBase B.base B.pmf M := by
  have heq : condMutualInfoBase B.base B.pmf id M (B.sideInfo i) =
      condEntropyBase B.base B.pmf M (B.sideInfo i) :=
    condMutualInfoBase_self_comp_eq_condEntropyBase B.base B.pmf id M (B.sideInfo i)
  rw [heq]
  exact condEntropyBase_le_entropyBase B.base B.pmf M (B.sideInfo i)

/-- Taking the maximum over all users $i \in K$ yields
$\max_{i \in K} I_q(X_{[N]}; M \mid \mathcal{S}_i) \le H_q(M)$. -/
theorem BroadcastModel.sup_condMutualInfoBase_le_entropyBase
    {μ : Type*} [Fintype K] [Nonempty K] [Fintype X] [Fintype μ] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (M : X → μ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
      condMutualInfoBase B.base B.pmf id M (B.sideInfo i)) ≤
        entropyBase B.base B.pmf M := by
  rw [Finset.sup'_le_iff]
  intro i _
  exact B.condMutualInfoBase_le_entropyBase M i

/-- **Single-letter converse bound for $R_{\mathrm{con}}(\mu)$**:
for any lossless broadcast message `M : X → μ`, $R_{\mathrm{con}}(\mu) \le H_q(M)$. -/
theorem BroadcastModel.converseRateOn_le_entropyBase
    {μ : Type*} [Fintype K] [Nonempty K] [Fintype X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) :
    B.converseRateOn μ ≤ entropyBase B.base B.pmf M := by
  have hmem :
      Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
        condMutualInfoBase B.base B.pmf id M (B.sideInfo i)) ∈ B.converseRateSetOn μ := by
    refine ⟨B.pmf.map fun x ↦ (x, M x), hM.satisfiesJointRecovery, ?_⟩
    congr 1; funext i; rw [condMutualInfoBase_map]; rfl
  exact (csInf_le (B.converseRateSetOn_bddBelow μ) hmem).trans
    (B.sup_condMutualInfoBase_le_entropyBase M)

/-- When `μ` embeds injectively into `Finset X`, any lossless broadcast message `M : X → μ`
satisfies $R_{\mathrm{con}} \le H_q(M)$. -/
theorem BroadcastModel.converseRate_le_entropyBase_of_injective
    {μ : Type*} [Fintype K] [Nonempty K] [Fintype X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M)
    {g : μ → Finset X} (hg : Function.Injective g) :
    B.converseRate ≤ entropyBase B.base B.pmf M := by
  have hmem :
      Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦
        condMutualInfoBase B.base B.pmf id M (B.sideInfo i)) ∈ B.converseRateSet :=
    B.converseRateSetOn_mono_of_injective hg
      ⟨B.pmf.map fun x ↦ (x, M x), hM.satisfiesJointRecovery, by
        congr 1; funext i; rw [condMutualInfoBase_map]; rfl⟩
  exact (csInf_le B.converseRateSet_bddBelow hmem).trans
    (B.sup_condMutualInfoBase_le_entropyBase M)

/-- Prefix projection $X^{< k} = (X_s)_{s < k}$ of an $n$-tuple random variable
`X_seq : Ω → (Fin n → X)` onto coordinates strictly preceding $k \in \mathbb{N}$. -/
def seqPrefix {Ω : Type*} {n : ℕ} (X_seq : Ω → (Fin n → X)) (k : ℕ) (ω : Ω) :
    {s : Fin n // s.1 < k} → X :=
  fun s ↦ X_seq ω s.1

/-- Evaluation lemma for `seqPrefix`. -/
@[simp] theorem seqPrefix_apply {Ω : Type*} {n : ℕ} (X_seq : Ω → (Fin n → X)) (k : ℕ) (ω : Ω)
    (s : {s : Fin n // s.1 < k}) : seqPrefix X_seq k ω s = X_seq ω s.1 := by rfl

/-- **Multivariate conditional mutual-information chain rule (Proof of Theorem 1, step (c))**:
$I_q(X^n; M \mid S) = \sum_{t \in \mathrm{Fin}\,n} I_q(X_t; M \mid X^{< t}, S)$. -/
theorem condMutualInfoBase_pi_eq_sum
    {Ω μ S_type : Type*} [Fintype X] [Fintype μ] [Fintype S_type]
    (q : ℕ) (p : PMF Ω) (n : ℕ) (X_seq : Ω → (Fin n → X)) (M : Ω → μ) (S_rv : Ω → S_type) :
    condMutualInfoBase q p X_seq M S_rv =
      ∑ t : Fin n, condMutualInfoBase q p (fun ω ↦ X_seq ω t) M
        (fun ω ↦ (seqPrefix X_seq t.1 ω, S_rv ω)) := by
  have hstep : ∀ t : Fin n,
      condMutualInfoBase q p (fun ω ↦ X_seq ω t) M
        (fun ω ↦ (seqPrefix X_seq t.1 ω, S_rv ω)) =
      condEntropyBase q p M (fun ω ↦ (seqPrefix X_seq t.1 ω, S_rv ω)) -
        condEntropyBase q p M (fun ω ↦ (seqPrefix X_seq (t.1 + 1) ω, S_rv ω)) := fun t ↦ by
    rw [condMutualInfoBase_eq_right_sub_condEntropyBase]
    congr 1
    let split : ({s : Fin n // s.1 < t.1 + 1} → X) × S_type →
        X × (({s : Fin n // s.1 < t.1} → X) × S_type) :=
      fun fs ↦ (fs.1 ⟨t, Nat.lt_succ_self t.1⟩,
        (fun s ↦ fs.1 ⟨s.1, Nat.lt_succ_of_lt s.2⟩, fs.2))
    have hinj : Function.Injective split := by
      rintro ⟨f₁, s₁⟩ ⟨f₂, s₂⟩ h
      obtain ⟨ht, hrest⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨hlt, hs⟩ := Prod.mk.injEq .. ▸ hrest
      refine Prod.ext (funext fun ⟨s, hs_lt⟩ ↦ ?_) hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs_lt with hst | hst
      · exact congrFun hlt ⟨s, hst⟩
      · have hseq : (⟨s, hs_lt⟩ : {s : Fin n // s.1 < t.1 + 1}) =
            ⟨t, Nat.lt_succ_self t.1⟩ := Subtype.ext (Fin.ext hst)
        rw [hseq, ht]
    have heq_split :
        (fun ω ↦ (X_seq ω t, (seqPrefix X_seq t.1 ω, S_rv ω))) =
          split ∘ fun ω ↦ (seqPrefix X_seq (t.1 + 1) ω, S_rv ω) := rfl
    rw [heq_split]
    exact condEntropyBase_comp_right_of_injective q p M
      (fun ω ↦ (seqPrefix X_seq (t.1 + 1) ω, S_rv ω)) hinj
  simp_rw [hstep]
  let F : ℕ → ℝ := fun k ↦ condEntropyBase q p M (fun ω ↦ (seqPrefix X_seq k ω, S_rv ω))
  change condMutualInfoBase q p X_seq M S_rv = ∑ t : Fin n, (F t.1 - F (t.1 + 1))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)), Finset.sum_range_sub' F n]
  have hF0 : F 0 = condEntropyBase q p M S_rv := by
    dsimp [F]
    let g0 : S_type → ({s : Fin n // s.1 < 0} → X) × S_type :=
      fun s ↦ (fun i ↦ False.elim (Nat.not_lt_zero i.1.1 i.2), s)
    have hinj0 : Function.Injective g0 := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2
    have heq0 : (fun ω ↦ (seqPrefix X_seq 0 ω, S_rv ω)) = g0 ∘ S_rv := by
      funext ω; refine Prod.ext (funext fun i ↦ False.elim (Nat.not_lt_zero i.1.1 i.2)) rfl
    rw [heq0]
    exact condEntropyBase_comp_right_of_injective q p M S_rv hinj0
  have hFn : F n = condEntropyBase q p M (fun ω ↦ (X_seq ω, S_rv ω)) := by
    dsimp [F]
    let gn : (Fin n → X) × S_type → ({s : Fin n // s.1 < n} → X) × S_type :=
      fun xs ↦ (fun s ↦ xs.1 s.1, xs.2)
    have hinjn : Function.Injective gn := by
      rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
      obtain ⟨hx, hs⟩ := Prod.mk.injEq .. ▸ h
      exact Prod.ext (funext fun t ↦ congrFun hx ⟨t, t.2⟩) hs
    have heqn : (fun ω ↦ (seqPrefix X_seq n ω, S_rv ω)) = gn ∘ fun ω ↦ (X_seq ω, S_rv ω) := rfl
    rw [heqn]
    exact condEntropyBase_comp_right_of_injective q p M (fun ω ↦ (X_seq ω, S_rv ω)) hinjn
  rw [hF0, hFn, condMutualInfoBase_eq_right_sub_condEntropyBase]

/-- Strict past source sequence $X_{[N]}^{t-1} = (X_s)_{s < t}$. -/
def BroadcastModel.pastX {n : ℕ} (t : Fin n) (x : Fin n → X) :
    {s : Fin n // s < t} → X :=
  fun s ↦ x s.1

/-- Evaluation lemma for `BroadcastModel.pastX`. -/
@[simp] theorem BroadcastModel.pastX_apply {n : ℕ} (t : Fin n) (x : Fin n → X)
    (s : {s : Fin n // s < t}) : BroadcastModel.pastX t x s = x s.1 := by rfl

/-- Strict future side-information sequence $\mathcal{S}_{i, t+1}^n = (\mathcal{S}_{i, s})_{t < s}$
for user $i \in K$. -/
def BroadcastModel.futureS {n : ℕ} (B : BroadcastModel K X S Z) (i : K) (t : Fin n)
    (x : Fin n → X) : {s : Fin n // t < s} → S i :=
  fun s ↦ B.sideInfo i (x s.1)

/-- Evaluation lemma for `BroadcastModel.futureS`. -/
@[simp] theorem BroadcastModel.futureS_apply {n : ℕ} (B : BroadcastModel K X S Z) (i : K)
    (t : Fin n) (x : Fin n → X) (s : {s : Fin n // t < s}) :
    B.futureS i t x s = B.sideInfo i (x s.1) := by rfl

/-- Auxiliary converse random variable
$U_{i, t}(x) = (M(x), X_{[N]}^{t-1}(x), \mathcal{S}_{i, t+1}^n(x))$ in the $n$-block converse
proof of Theorem 1. -/
def BroadcastModel.auxU {n : ℕ} {μ : Type*} (B : BroadcastModel K X S Z)
    (M : (Fin n → X) → μ) (i : K) (t : Fin n) (x : Fin n → X) :
    μ × ({s : Fin n // s < t} → X) × ({s : Fin n // t < s} → S i) :=
  (M x, BroadcastModel.pastX t x, B.futureS i t x)

/-- Evaluation lemma for `BroadcastModel.auxU`. -/
@[simp] theorem BroadcastModel.auxU_apply {n : ℕ} {μ : Type*} (B : BroadcastModel K X S Z)
    (M : (Fin n → X) → μ) (i : K) (t : Fin n) (x : Fin n → X) :
    B.auxU M i t x = (M x, BroadcastModel.pastX t x, B.futureS i t x) := by rfl

/-- **Single-coordinate demand recovery from the converse auxiliary variable $U_{i, t}$**:
under `B.SatisfiesBlockRecovery n M`, $H_q(f_{i, t} \mid U_{i, t}, \mathcal{S}_{i, t}) = 0$. -/
theorem BroadcastModel.condEntropyBase_demand_auxU_eq_zero
    {n : ℕ} {μ : Type*} [Fintype X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) {M : (Fin n → X) → μ}
    (hM : B.SatisfiesBlockRecovery n M) (i : K) (t : Fin n) :
    condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ B.demand i (x t))
      (fun x ↦ (B.auxU M i t x, B.sideInfo i (x t))) = 0 := by
  rw [condEntropyBase_eq_zero_iff_support B.two_le_base]
  intro x₁ x₂ hx₁ hx₂ hEq
  obtain ⟨hU, hSt⟩ := Prod.mk.injEq .. ▸ hEq
  obtain ⟨hM_eq, hRest⟩ := Prod.mk.injEq .. ▸ hU
  obtain ⟨hPast, hFut⟩ := Prod.mk.injEq .. ▸ hRest
  have hSide_eq : (B.blockModel n).sideInfo i x₁ = (B.blockModel n).sideInfo i x₂ := by
    funext s
    simp only [BroadcastModel.blockModel_sideInfo]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact congrArg (B.sideInfo i) (congrFun hPast ⟨s, hlt⟩)
    · exact hSt
    · exact congrFun hFut ⟨s, hgt⟩
  have hMi : condEntropyBase (B.blockModel n).base (B.blockModel n).pmf
      ((B.blockModel n).demand i) (fun x ↦ (M x, (B.blockModel n).sideInfo i x)) = 0 :=
    ((B.blockModel n).satisfiesRecovery_iff M).mp ((B.satisfiesBlockRecovery_iff n M).mp hM) i
  rw [B.blockModel_base n] at hMi
  have hBlock :=
    (condEntropyBase_eq_zero_iff_support B.two_le_base (B.blockModel n).pmf
      ((B.blockModel n).demand i)
      (fun x ↦ (M x, (B.blockModel n).sideInfo i x))).mp hMi
      x₁ x₂ hx₁ hx₂ (Prod.ext hM_eq hSide_eq)
  simpa only [BroadcastModel.blockModel_demand] using congrFun hBlock t

/-- **$n$-block i.i.d. converse chain of Theorem 1 (steps (a)–(c))**:
$\sum_{t \in \mathrm{Fin}\,n} I_q(X_{[N], t}; M \mid X_{[N]}^{< t}, \mathcal{S}_i^n) \le H_q(M)$. -/
theorem BroadcastModel.sum_block_condMutualInfoBase_le_entropyBase
    {n : ℕ} {μ : Type*} [Fintype X] [Fintype μ] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (M : (Fin n → X) → μ) (i : K) :
    (∑ t : Fin n, condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) M
      (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x))) ≤
        entropyBase B.base (B.blockModel n).pmf M := by
  have hchain := condMutualInfoBase_pi_eq_sum B.base (B.blockModel n).pmf n id M
    ((B.blockModel n).sideInfo i)
  dsimp only [id] at hchain
  rw [← hchain]
  simpa only [BroadcastModel.blockModel_base] using
    (B.blockModel n).condMutualInfoBase_le_entropyBase M i

/-- **Step (d) identity in the $n$-block converse proof of Theorem 1**:
$I_q(X_{[N],t}; M \mid X_{[N]}^{< t}, \mathcal{S}_i^n) =
I_q(X_{[N],t}; U_{i,t} \mid \mathcal{S}_{i,t})$. -/
theorem BroadcastModel.block_condMutualInfoBase_eq_auxU
    {n : ℕ} {μ : Type*} [Fintype X] [Fintype μ] [∀ i, Fintype (S i)]
    (B : BroadcastModel K X S Z) (M : (Fin n → X) → μ) (i : K) (t : Fin n) :
    condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) M
      (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) =
    condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) (B.auxU M i t)
      (fun x ↦ B.sideInfo i (x t)) := by
  classical
  rw [condMutualInfoBase_def, condMutualInfoBase_def]
  have h1 :
      condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
        (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) =
      condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
        (fun x ↦ B.sideInfo i (x t)) := by
    apply le_antisymm
    · have hproj : (fun x : Fin n → X ↦ B.sideInfo i (x t)) =
          (fun ps : ({s : Fin n // s.1 < t.1} → X) × (Fin n → S i) ↦ ps.2 t) ∘
            fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x) := by funext x; simp
      rw [hproj]
      exact condEntropyBase_le_comp_right B.base (B.blockModel n).pmf (fun x ↦ x t) _ _
    · let rest : (Fin n → X) → ({s : Fin n // s ≠ t} → X) := fun x s ↦ x s.1
      let φ : S i × ({s : Fin n // s ≠ t} → X) →
          ({s : Fin n // s.1 < t.1} → X) × (Fin n → S i) :=
        fun sr ↦ (fun s ↦ sr.2 ⟨s.1, Fin.ne_of_lt s.2⟩,
          fun s ↦ if h : s = t then sr.1 else B.sideInfo i (sr.2 ⟨s, h⟩))
      have hφ : (fun x : Fin n → X ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) =
          φ ∘ fun x ↦ (B.sideInfo i (x t), rest x) := by
        funext x; refine Prod.ext rfl (funext fun s ↦ ?_)
        simp only [Function.comp_apply, BroadcastModel.blockModel_sideInfo, φ, rest]
        split_ifs with hst <;> [subst hst; skip] <;> rfl
      have hle : condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
            (fun x ↦ (B.sideInfo i (x t), rest x)) ≤
          condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
            (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) :=
        hφ ▸ condEntropyBase_le_comp_right B.base (B.blockModel n).pmf (fun x ↦ x t) _ φ
      have hchain := condEntropyBase_prod_left B.base (B.blockModel n).pmf
        (fun x ↦ x t) (fun x ↦ B.sideInfo i (x t)) rest
      have hind1 : condEntropyBase B.base (B.blockModel n).pmf
          (fun x ↦ (x t, B.sideInfo i (x t))) rest =
          entropyBase B.base B.pmf (fun x ↦ (x, B.sideInfo i x)) := by
        rw [B.blockModel_pmf n]
        exact condEntropyBase_pi_coord_compl B.base n B.pmf (fun x ↦ (x, B.sideInfo i x)) t
      have hind2 : condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ B.sideInfo i (x t)) rest =
          entropyBase B.base B.pmf (B.sideInfo i) := by
        rw [B.blockModel_pmf n]
        exact condEntropyBase_pi_coord_compl B.base n B.pmf (B.sideInfo i) t
      have hmarg : condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
          (fun x ↦ B.sideInfo i (x t)) = condEntropyBase B.base B.pmf id (B.sideInfo i) := by
        rw [← pmf_pi_map_eval n B.pmf t, condEntropyBase_map, B.blockModel_pmf n]; rfl
      rw [hmarg, condEntropyBase_def]; dsimp only [id]; linarith
  have h2 :
      condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
        (fun x ↦ (M x, (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x))) =
      condEntropyBase B.base (B.blockModel n).pmf (fun x ↦ x t)
        (fun x ↦ (B.auxU M i t x, B.sideInfo i (x t))) := by
    let ψ₁ : μ × (({s : Fin n // s.1 < t.1} → X) × (Fin n → S i)) →
        (μ × ({s : Fin n // s < t} → X) × ({s : Fin n // t < s} → S i)) × S i :=
      fun a ↦ ((a.1, fun s ↦ a.2.1 ⟨s.1, s.2⟩, fun s ↦ a.2.2 s.1), a.2.2 t)
    let ψ₂ : (μ × ({s : Fin n // s < t} → X) × ({s : Fin n // t < s} → S i)) × S i →
        μ × (({s : Fin n // s.1 < t.1} → X) × (Fin n → S i)) :=
      fun b ↦ (b.1.1, fun s ↦ b.1.2.1 ⟨s.1, s.2⟩,
        fun s ↦ if h1 : s < t then B.sideInfo i (b.1.2.1 ⟨s, h1⟩)
          else if h2 : t < s then b.1.2.2 ⟨s, h2⟩ else b.2)
    have hψ₁ : (fun x : Fin n → X ↦ (B.auxU M i t x, B.sideInfo i (x t))) =
        ψ₁ ∘ fun x ↦ (M x, (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) := by
      funext x
      exact Prod.ext (Prod.ext rfl (Prod.ext (funext fun _ ↦ rfl)
        (funext fun s ↦ (B.blockModel_sideInfo n i x s.1).symm)))
        (B.blockModel_sideInfo n i x t).symm
    have hψ₂ : (fun x : Fin n → X ↦ (M x, (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x))) =
        ψ₂ ∘ fun x ↦ (B.auxU M i t x, B.sideInfo i (x t)) := by
      funext x; refine Prod.ext rfl (Prod.ext rfl (funext fun s ↦ ?_))
      simp only [Function.comp_apply, BroadcastModel.blockModel_sideInfo, ψ₂,
        BroadcastModel.auxU_apply, BroadcastModel.pastX_apply, BroadcastModel.futureS_apply]
      split_ifs with hlt hgt
      · rfl
      · rfl
      · have heq : s = t := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt); subst heq; rfl
    exact le_antisymm
      (hψ₁ ▸ condEntropyBase_le_comp_right B.base (B.blockModel n).pmf (fun x ↦ x t) _ ψ₁)
      (hψ₂ ▸ condEntropyBase_le_comp_right B.base (B.blockModel n).pmf (fun x ↦ x t) _ ψ₂)
  rw [h1, h2]

/-- Coordinatewise valid point-to-point MIS channel construction from the $n$-block auxiliary
variable $U_{i, t}$ (for the repaired per-user $n$-block converse). -/
private theorem BroadcastModel.exists_isValidPointToPointMISChannel_auxU
    {n : ℕ} {μ : Type*} [Fintype X] [DecidableEq X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) {M : (Fin n → X) → μ}
    (hM : B.SatisfiesBlockRecovery n M) (i : K) (t : Fin n)
    [DecidableRel (charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x))
      (fun xy ↦ B.demand i xy.1)).Adj] :
    ∃ P_XYW : PMF ((X × S i) × Finset X),
      IsValidPointToPointMISChannel (B.pmf.map fun x ↦ (x, B.sideInfo i x))
        (fun xy ↦ B.demand i xy.1) P_XYW ∧
      condMutualInfoBase B.base P_XYW (fun xyw ↦ xyw.1.1) (fun xyw ↦ xyw.2)
        (fun xyw ↦ xyw.1.2) ≤
      condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) M
        (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) := by
  classical
  let α := μ × ({s : Fin n // s < t} → X) × ({s : Fin n // t < s} → S i)
  let P_i : PMF (X × S i) := B.pmf.map fun x ↦ (x, B.sideInfo i x)
  let f_i : X × S i → Z i := fun xy ↦ B.demand i xy.1
  let P_t : PMF (X × α) := (B.blockModel n).pmf.map fun x ↦ (x t, B.auxU M i t x)
  have hPt_fst : P_t.map Prod.fst = B.pmf := by
    rw [PMF.map_comp]; change (B.blockModel n).pmf.map (fun x : Fin n → X ↦ x t) = B.pmf
    rw [B.blockModel_pmf n]; exact pmf_pi_map_eval n B.pmf t
  let I : α → Finset X := fun u ↦ Finset.univ.filter fun x ↦ P_t (x, u) ≠ 0
  have hInd : ∀ u : α, (charGraph P_i f_i).IsIndepSet (I u : Set X) := by
    intro u x₁ hx₁ x₂ hx₂ _ hadj
    rw [← B.userCharGraph_eq_charGraph i, B.userCharGraph_adj] at hadj
    obtain ⟨hd_ne, hs_eq, _, _⟩ := hadj
    have hex : ∀ x : X, P_t (x, u) ≠ 0 →
        ∃ v : Fin n → X, (B.blockModel n).pmf v ≠ 0 ∧ v t = x ∧ B.auxU M i t v = u := by
      intro x hne; rw [PMF.map_apply] at hne; by_contra! hall
      refine hne (tsum_eq_zero_iff.mpr fun v ↦ ?_)
      split_ifs with heq
      · obtain ⟨hx_eq, hu_eq⟩ := Prod.mk.injEq .. ▸ heq
        by_contra hv; exact hall v hv hx_eq.symm hu_eq.symm
      · rfl
    obtain ⟨v₁, hv₁, hvt₁, hvu₁⟩ := hex x₁ (Finset.mem_filter.mp hx₁).2
    obtain ⟨v₂, hv₂, hvt₂, hvu₂⟩ := hex x₂ (Finset.mem_filter.mp hx₂).2
    have hrec := (condEntropyBase_eq_zero_iff_support B.two_le_base (B.blockModel n).pmf
      (fun x ↦ B.demand i (x t)) (fun x ↦ (B.auxU M i t x, B.sideInfo i (x t)))).mp
      (B.condEntropyBase_demand_auxU_eq_zero hM i t)
    have hpair : (B.auxU M i t v₁, B.sideInfo i (v₁ t)) =
        (B.auxU M i t v₂, B.sideInfo i (v₂ t)) :=
      Prod.ext (hvu₁.trans hvu₂.symm) (by rw [hvt₁, hvt₂, hs_eq])
    exact hd_ne (by simpa [hvt₁, hvt₂] using hrec v₁ v₂ hv₁ hv₂ hpair)
  choose W_t hWt using fun u : α ↦
    exists_mem_maxIndepSetFinset_of_isIndepSet (charGraph P_i f_i) (hInd u)
  let P_XYW : PMF ((X × S i) × Finset X) :=
    P_t.map fun xu ↦ ((xu.1, B.sideInfo i xu.1), W_t xu.2)
  refine ⟨P_XYW, ?_, ?_⟩
  · rw [isValidPointToPointMISChannel_iff_condMutualInfoBase_eq_zero B.two_le_base]
    refine ⟨?_, ?_, fun x y w hne ↦ ?_⟩
    · rw [PMF.map_comp]; change P_t.map ((fun x : X ↦ (x, B.sideInfo i x)) ∘ Prod.fst) = P_i
      rw [← PMF.map_comp, hPt_fst]
    · rw [condMutualInfoBase_map, condMutualInfoBase_def]
      have h0 : condEntropyBase B.base P_t (B.sideInfo i ∘ Prod.fst) Prod.fst = 0 :=
        condEntropyBase_comp_self B.base P_t (B.sideInfo i) Prod.fst
      have hzero : condEntropyBase B.base P_t (B.sideInfo i ∘ Prod.fst)
          (fun xu ↦ ((W_t ∘ Prod.snd) xu, xu.1)) = 0 :=
        le_antisymm ((condEntropyBase_prod_right_le B.base P_t
          (B.sideInfo i ∘ Prod.fst) (W_t ∘ Prod.snd) Prod.fst).trans_eq h0)
          (condEntropyBase_nonneg B.base P_t _ _)
      change condEntropyBase B.base P_t (B.sideInfo i ∘ Prod.fst) Prod.fst -
        condEntropyBase B.base P_t (B.sideInfo i ∘ Prod.fst)
          (fun xu ↦ ((W_t ∘ Prod.snd) xu, xu.1)) = 0
      rw [h0, hzero, sub_self]
    · rw [PMF.map_apply] at hne
      have hex : ∃ xu : X × α,
          ((x, y), w) = ((xu.1, B.sideInfo i xu.1), W_t xu.2) ∧ P_t xu ≠ 0 := by
        by_contra! hall; refine hne (tsum_eq_zero_iff.mpr fun xu ↦ ?_)
        split_ifs with heq
        · exact hall xu heq
        · rfl
      obtain ⟨⟨x', u⟩, heq, hpne⟩ := hex
      obtain ⟨hxy, rfl⟩ := Prod.mk.injEq .. ▸ heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hxy
      exact ⟨(hWt u).1, (hWt u).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne⟩)⟩
  · rw [B.block_condMutualInfoBase_eq_auxU M i t, condMutualInfoBase_map]
    refine (condMutualInfoBase_comp_middle_le B.base P_t Prod.fst Prod.snd
      (fun xu ↦ B.sideInfo i xu.1) W_t).trans_eq ?_
    rw [condMutualInfoBase_map]; rfl

/-- **Repaired per-user $n$-block converse for Theorem 1**:
for $n \ge 1$, any lossless $n$-block message `M : (Fin n → X) → μ`, and any user $i \in K$,
$B.\mathrm{userPointToPointRate}\,i \le H_q(M) / n$. -/
theorem BroadcastModel.userPointToPointRate_le_block_entropyBase_div
    {n : ℕ} {μ : Type*} [Fintype X] [DecidableEq X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) (hn : 1 ≤ n) {M : (Fin n → X) → μ}
    (hM : B.SatisfiesBlockRecovery n M) (i : K)
    [DecidableRel (charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x))
      (fun xy ↦ B.demand i xy.1)).Adj] :
    B.userPointToPointRate i ≤ entropyBase B.base (B.blockModel n).pmf M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_pos, BroadcastModel.userPointToPointRate_def]
  have hcoord : ∀ t : Fin n,
      pointToPointRate B.base (B.pmf.map fun x ↦ (x, B.sideInfo i x))
          (fun xy ↦ B.demand i xy.1) ≤
        condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) M
          (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) := fun t ↦ by
    obtain ⟨P_XYW, hValid, hle⟩ := B.exists_isValidPointToPointMISChannel_auxU hM i t
    exact (pointToPointRate_le_of_isValidPointToPointMISChannel B.base _ _ hValid).trans hle
  calc pointToPointRate B.base (B.pmf.map fun x ↦ (x, B.sideInfo i x))
          (fun xy ↦ B.demand i xy.1) * (n : ℝ)
      = ∑ _ : Fin n, pointToPointRate B.base (B.pmf.map fun x ↦ (x, B.sideInfo i x))
          (fun xy ↦ B.demand i xy.1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t : Fin n, condMutualInfoBase B.base (B.blockModel n).pmf (fun x ↦ x t) M
          (fun x ↦ (seqPrefix id t.1 x, (B.blockModel n).sideInfo i x)) :=
        Finset.sum_le_sum fun t _ ↦ hcoord t
    _ ≤ entropyBase B.base (B.blockModel n).pmf M :=
        B.sum_block_condMutualInfoBase_le_entropyBase M i

/-- **Per-user $n$-block converse maximum bound**:
$\max_{i \in K} B.\mathrm{userPointToPointRate}\,i \le H_q(M) / n$. -/
theorem BroadcastModel.sup_userPointToPointRate_le_block_entropyBase_div
    {n : ℕ} {μ : Type*} [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X] [Fintype μ]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]
    (B : BroadcastModel K X S Z) (hn : 1 ≤ n) {M : (Fin n → X) → μ}
    (hM : B.SatisfiesBlockRecovery n M)
    [∀ i, DecidableRel (charGraph (B.pmf.map fun x ↦ (x, B.sideInfo i x))
      (fun xy ↦ B.demand i xy.1)).Adj] :
    Finset.univ.sup' Finset.univ_nonempty (fun i : K ↦ B.userPointToPointRate i) ≤
      entropyBase B.base (B.blockModel n).pmf M / (n : ℝ) :=
  (Finset.sup'_le_iff ..).mpr fun i _ ↦ B.userPointToPointRate_le_block_entropyBase_div hn hM i

end BlockConverse

/-! ### 4. Proposition 1: Joint Demand Converse Bound -/

section JointDemandConversePi

variable {Ω ι Y : Type*} {Z : ι → Type*} [Fintype ι] [DecidableEq ι]
variable [∀ i, Fintype (Z i)] [Fintype Y]

/-- **Equation (13)**:
for $q \ge 2$, $H_q(f'_1, \dots, f'_K \mid V) = 0$ iff $H_q(f'_i \mid V) = 0$ for all $i$.
Note: under Eq. (1) with non-trivial side information, $H_q(f_i \mid M) = 0$ does not hold in
general; see `README.md#formalization-notes` and the disproofs in `Example1.lean` and
`Example2.lean`. -/
theorem condEntropyBase_pi_eq_zero_iff
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (V : Ω → Y) :
    condEntropyBase q p (fun ω i ↦ f' i ω) V = 0 ↔
      ∀ i : ι, condEntropyBase q p (f' i) V = 0 := by
  simp_rw [condEntropyBase_eq_zero_iff_support hq, funext_iff]
  exact ⟨fun h i ω₁ ω₂ h₁ h₂ hV ↦ h ω₁ ω₂ h₁ h₂ hV i,
    fun h ω₁ ω₂ h₁ h₂ hV i ↦ h i ω₁ ω₂ h₁ h₂ hV⟩

/-- **Equation (13)**: if $H_q(f'_i \mid V) = 0$ for all $i \in \iota$ ($q \ge 2$), then
$H_q(f'_1, \dots, f'_K \mid V) = 0$. (Does not follow from Eq. (1) in general; see
`README.md#formalization-notes`.) -/
theorem condEntropyBase_pi_eq_zero
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (V : Ω → Y)
    (h : ∀ i : ι, condEntropyBase q p (f' i) V = 0) :
    condEntropyBase q p (fun ω i ↦ f' i ω) V = 0 :=
  (condEntropyBase_pi_eq_zero_iff hq p f' V).mpr h

/-- **Equation (14)**:
when $H_q(f'_i \mid M) = 0$ for all $i \in \iota$,
$I_q(f'_1, \dots, f'_K; M) = H_q(f'_1, \dots, f'_K)$. -/
theorem mutualInfoBase_pi_eq_entropyBase
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (M : Ω → Y)
    (h : ∀ i : ι, condEntropyBase q p (f' i) M = 0) :
    mutualInfoBase q p (fun ω i ↦ f' i ω) M = entropyBase q p (fun ω i ↦ f' i ω) := by
  rw [mutualInfoBase_def, condEntropyBase_pi_eq_zero hq p f' M h, sub_zero]

/-- **Equation (15)**:
$I_q(f'_1, \dots, f'_K; M) = H_q(M) - H_q(M \mid f'_1, \dots, f'_K)$. -/
theorem mutualInfoBase_pi_eq_sub_condEntropyBase
    (q : ℕ) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (M : Ω → Y) :
    mutualInfoBase q p (fun ω i ↦ f' i ω) M =
      entropyBase q p M - condEntropyBase q p M (fun ω i ↦ f' i ω) :=
  mutualInfoBase_eq_right_sub_condEntropyBase q p (fun ω i ↦ f' i ω) M

/-- Combining Equations (14) and (15): when $H_q(f'_i \mid M) = 0$ for all $i \in \iota$,
$H_q(f'_1, \dots, f'_K) = H_q(M) - H_q(M \mid f'_1, \dots, f'_K)$. -/
theorem entropyBase_pi_eq_sub_condEntropyBase
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (M : Ω → Y)
    (h : ∀ i : ι, condEntropyBase q p (f' i) M = 0) :
    entropyBase q p (fun ω i ↦ f' i ω) =
      entropyBase q p M - condEntropyBase q p M (fun ω i ↦ f' i ω) := by
  rw [← mutualInfoBase_pi_eq_entropyBase hq p f' M h, mutualInfoBase_pi_eq_sub_condEntropyBase]

/-- **Proposition 1 (`\label{prop-lower-bound-mutual-info}`, Eq. 12)**:
under unconditioned recovery $H_q(f'_i \mid M) = 0$ for all $i \in \iota$,
$H_q(f'_1, \dots, f'_K) \le H_q(M)$. (Note: Eq. (13) does not follow from Eq. (1) in general;
see `README.md#formalization-notes` and the disproofs in `Example1.lean` and `Example2.lean`.) -/
theorem entropyBase_pi_le_of_condEntropyBase_eq_zero
    {q : ℕ} (hq : 2 ≤ q) (p : PMF Ω) (f' : ∀ i : ι, Ω → Z i) (M : Ω → Y)
    (h : ∀ i : ι, condEntropyBase q p (f' i) M = 0) :
    entropyBase q p (fun ω i ↦ f' i ω) ≤ entropyBase q p M := by
  rw [entropyBase_pi_eq_sub_condEntropyBase hq p f' M h]
  linarith [condEntropyBase_nonneg q p M (fun ω i ↦ f' i ω)]

end JointDemandConversePi

section JointDemandConverse

variable {Ω K X Y : Type*} {S Z : K → Type*}

/-- Conditional version of Proposition 1: if $H_q(U \mid M, S) = 0$, then
$H_q(U \mid S) = H_q(M \mid S) - H_q(M \mid U, S)$. -/
theorem condEntropyBase_eq_sub_of_condEntropyBase_eq_zero
    {U_type S_type : Type*} [Fintype U_type] [Fintype Y] [Fintype S_type]
    (q : ℕ) (p : PMF Ω) (U : Ω → U_type) (M : Ω → Y) (S_rv : Ω → S_type)
    (h : condEntropyBase q p U (fun ω ↦ (M ω, S_rv ω)) = 0) :
    condEntropyBase q p U S_rv =
      condEntropyBase q p M S_rv - condEntropyBase q p M (fun ω ↦ (U ω, S_rv ω)) := by
  linarith [condMutualInfoBase_def q p U M S_rv,
    condMutualInfoBase_eq_right_sub_condEntropyBase q p U M S_rv]

/-- If $H_q(U \mid M, S) = 0$, then $H_q(U \mid S) \le H_q(M \mid S)$. -/
theorem condEntropyBase_le_of_condEntropyBase_eq_zero
    {U_type S_type : Type*} [Fintype U_type] [Fintype Y] [Fintype S_type]
    (q : ℕ) (p : PMF Ω) (U : Ω → U_type) (M : Ω → Y) (S_rv : Ω → S_type)
    (h : condEntropyBase q p U (fun ω ↦ (M ω, S_rv ω)) = 0) :
    condEntropyBase q p U S_rv ≤ condEntropyBase q p M S_rv := by
  rw [condEntropyBase_eq_sub_of_condEntropyBase_eq_zero q p U M S_rv h]
  linarith [condEntropyBase_nonneg q p M (fun ω ↦ (U ω, S_rv ω))]

/-- Under `B.SatisfiesRecovery M`, $H_q(f_i \mid \mathcal{S}_i) \le H_q(M \mid \mathcal{S}_i)$. -/
theorem BroadcastModel.condEntropyBase_demand_le_condEntropyBase
    {μ : Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) (i : K) :
    condEntropyBase B.base B.pmf (B.demand i) (B.sideInfo i) ≤
      condEntropyBase B.base B.pmf M (B.sideInfo i) :=
  condEntropyBase_le_of_condEntropyBase_eq_zero B.base B.pmf (B.demand i) M (B.sideInfo i)
    ((B.satisfiesRecovery_iff M).mp hM i)

/-- Single-user conditional entropy lower bound under Eq. (1):
$H_q(f_i \mid \mathcal{S}_i) \le H_q(M)$. -/
theorem BroadcastModel.condEntropyBase_demand_le_entropyBase
    {μ : Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) (i : K) :
    condEntropyBase B.base B.pmf (B.demand i) (B.sideInfo i) ≤
      entropyBase B.base B.pmf M :=
  (B.condEntropyBase_demand_le_condEntropyBase hM i).trans
    (condEntropyBase_le_entropyBase B.base B.pmf M (B.sideInfo i))

/-- Joint demand tuple $f_{[K]}(x) = (f_i(x))_{i \in K}$ of all users in `B`. -/
def BroadcastModel.jointDemand (B : BroadcastModel K X S Z) (x : X) (i : K) : Z i :=
  B.demand i x

/-- Evaluation lemma for `BroadcastModel.jointDemand`. -/
@[simp] theorem BroadcastModel.jointDemand_apply (B : BroadcastModel K X S Z) (x : X) (i : K) :
    B.jointDemand x i = B.demand i x := by rfl

/-- Pooled side-information tuple $\mathcal{S}_{[K]}(x) = (\mathcal{S}_i(x))_{i \in K}$. -/
def BroadcastModel.jointSideInfo (B : BroadcastModel K X S Z) (x : X) (i : K) : S i :=
  B.sideInfo i x

/-- Evaluation lemma for `BroadcastModel.jointSideInfo`. -/
@[simp] theorem BroadcastModel.jointSideInfo_apply (B : BroadcastModel K X S Z) (x : X) (i : K) :
    B.jointSideInfo x i = B.sideInfo i x := by rfl

/-- Under `B.SatisfiesRecovery M`, $H_q(f_1, \dots, f_K \mid M, \mathcal{S}_1, \dots, \mathcal{S}_K)
= 0$. -/
theorem BroadcastModel.condEntropyBase_jointDemand_eq_zero
    {μ : Type*} [Fintype K] [DecidableEq K]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) :
    condEntropyBase B.base B.pmf B.jointDemand (fun x ↦ (M x, B.jointSideInfo x)) = 0 := by
  refine condEntropyBase_pi_eq_zero B.two_le_base B.pmf B.demand
    (fun x ↦ (M x, B.jointSideInfo x)) fun i ↦ ?_
  have hle :
      condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.jointSideInfo x)) ≤
        condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.sideInfo i x)) :=
    condEntropyBase_le_comp_right B.base B.pmf (B.demand i)
      (fun x ↦ (M x, B.jointSideInfo x)) (fun ms : μ × (∀ j : K, S j) ↦ (ms.1, ms.2 i))
  linarith [condEntropyBase_nonneg B.base B.pmf (B.demand i)
    (fun x ↦ (M x, B.jointSideInfo x)), (B.satisfiesRecovery_iff M).mp hM i]

/-- Side-information-conditioned Proposition 1 bound:
$H_q(f_{[K]} \mid \mathcal{S}_{[K]}) \le H_q(M \mid \mathcal{S}_{[K]})$. -/
theorem BroadcastModel.condEntropyBase_jointDemand_le_condEntropyBase
    {μ : Type*} [Fintype K] [DecidableEq K]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) :
    condEntropyBase B.base B.pmf B.jointDemand B.jointSideInfo ≤
      condEntropyBase B.base B.pmf M B.jointSideInfo :=
  condEntropyBase_le_of_condEntropyBase_eq_zero B.base B.pmf B.jointDemand M B.jointSideInfo
    (B.condEntropyBase_jointDemand_eq_zero hM)

/-- Side-information-conditioned Proposition 1 bound:
$H_q(f_{[K]} \mid \mathcal{S}_{[K]}) \le H_q(M)$. -/
theorem BroadcastModel.condEntropyBase_jointDemand_le_entropyBase
    {μ : Type*} [Fintype K] [DecidableEq K]
    [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)] [Fintype μ]
    (B : BroadcastModel K X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) :
    condEntropyBase B.base B.pmf B.jointDemand B.jointSideInfo ≤
      entropyBase B.base B.pmf M :=
  (B.condEntropyBase_jointDemand_le_condEntropyBase hM).trans
    (condEntropyBase_le_entropyBase B.base B.pmf M B.jointSideInfo)

end JointDemandConverse

/-! ### 5. Proposition 2: Genie-Aided Lower Bound (Single-Letter and Normalized $n$-Block) -/

section GenieAidedBound

variable {K : ℕ} {X : Type*} {S Z : Fin K → Type*}

/-- Reindexing a `BroadcastModel` along an equivalence $\sigma : K_1 \simeq K_2$ of user index
sets. -/
def BroadcastModel.reindex {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) :
    BroadcastModel K₁ X (fun i ↦ S₂ (σ i)) (fun i ↦ Z₂ (σ i)) where
  base := B.base
  two_le_base := B.two_le_base
  pmf := B.pmf
  sideInfo i := B.sideInfo (σ i)
  demand i := B.demand (σ i)

/-- Base projection of `B.reindex σ`. -/
@[simp] theorem BroadcastModel.reindex_base {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) : (B.reindex σ).base = B.base := by rfl

/-- PMF projection of `B.reindex σ`. -/
@[simp] theorem BroadcastModel.reindex_pmf {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) : (B.reindex σ).pmf = B.pmf := by rfl

/-- Side-information projection of `B.reindex σ`. -/
@[simp] theorem BroadcastModel.reindex_sideInfo {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) (i : K₁) (x : X) :
    (B.reindex σ).sideInfo i x = B.sideInfo (σ i) x := by rfl

/-- Demand projection of `B.reindex σ`. -/
@[simp] theorem BroadcastModel.reindex_demand {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) (i : K₁) (x : X) :
    (B.reindex σ).demand i x = B.demand (σ i) x := by rfl

/-- Reindexing commutes with taking the $n$-block i.i.d. model. -/
private theorem BroadcastModel.blockModel_reindex {K₁ K₂ : Type*} {S₂ Z₂ : K₂ → Type*}
    (B : BroadcastModel K₂ X S₂ Z₂) (n : ℕ) (σ : K₁ ≃ K₂) :
    (B.blockModel n).reindex σ = (B.reindex σ).blockModel n := by
  ext <;> simp

/-- Reindexing the user set along an equivalence preserves `BroadcastModel.SatisfiesRecovery`. -/
theorem BroadcastModel.satisfiesRecovery_reindex_iff
    {K₁ K₂ μ : Type*} {S₂ Z₂ : K₂ → Type*}
    [∀ i, Fintype (S₂ i)] [∀ i, Fintype (Z₂ i)] [Fintype μ]
    (B : BroadcastModel K₂ X S₂ Z₂) (σ : K₁ ≃ K₂) (M : X → μ) :
    (B.reindex σ).SatisfiesRecovery M ↔ B.SatisfiesRecovery M := by
  rw [(B.reindex σ).satisfiesRecovery_iff, B.satisfiesRecovery_iff]
  exact ⟨fun h i ↦ by obtain ⟨j, rfl⟩ := σ.surjective i; exact h j, fun h i ↦ h (σ i)⟩

/-- **Genie conditioning tuple at user $i \in \mathrm{Fin}\,K$ (Proposition 2, Eq. 16)**:
side information $\{\mathcal{S}_j\}_{j \le i}$ and predecessor demands $\{f_j\}_{j < i}$. -/
def BroadcastModel.genieCond (B : BroadcastModel (Fin K) X S Z) (i : Fin K) (x : X) :
    (∀ j : {j : Fin K // j ≤ i}, S j.1) × (∀ j : {j : Fin K // j < i}, Z j.1) :=
  (fun j ↦ B.sideInfo j.1 x, fun j ↦ B.demand j.1 x)

/-- Evaluation lemma for `BroadcastModel.genieCond`. -/
@[simp] theorem BroadcastModel.genieCond_apply (B : BroadcastModel (Fin K) X S Z) (i : Fin K)
    (x : X) :
    B.genieCond i x = (fun j : {j : Fin K // j ≤ i} ↦ B.sideInfo j.1 x,
      fun j : {j : Fin K // j < i} ↦ B.demand j.1 x) := by rfl

/-- Stage-$k$ genie conditioning tuple ($0 \le k \le K$) used in telescoping. -/
def BroadcastModel.genieStage (B : BroadcastModel (Fin K) X S Z) (k : ℕ) (x : X) :
    (∀ j : {j : Fin K // j.1 ≤ k}, S j.1) × (∀ j : {j : Fin K // j.1 < k}, Z j.1) :=
  (fun j ↦ B.sideInfo j.1 x, fun j ↦ B.demand j.1 x)

/-- Evaluation lemma for `BroadcastModel.genieStage`. -/
@[simp] theorem BroadcastModel.genieStage_apply (B : BroadcastModel (Fin K) X S Z) (k : ℕ)
    (x : X) :
    B.genieStage k x = (fun j : {j : Fin K // j.1 ≤ k} ↦ B.sideInfo j.1 x,
      fun j : {j : Fin K // j.1 < k} ↦ B.demand j.1 x) := by rfl

section
variable [∀ i, Fintype (S i)] [∀ i, Fintype (Z i)]

/-- **Proposition 2 (`\label{prop-genie}`, Eq. 16 `\label{eq-geini-aided-rate}`)**:
genie-aided rate lower bound
$R_{\mathrm{Genie}} = \sum_{i=1}^K H_q(f_i \mid \mathcal{S}_{[i-1]}, \mathcal{S}_i,
\{f_{i'}\}_{i' \in [i-1]})$. -/
def BroadcastModel.genieRate (B : BroadcastModel (Fin K) X S Z) : ℝ :=
  ∑ i : Fin K, condEntropyBase B.base B.pmf (B.demand i) (B.genieCond i)

/-- Definitional unfolding of `BroadcastModel.genieRate`. -/
lemma BroadcastModel.genieRate_def (B : BroadcastModel (Fin K) X S Z) :
    B.genieRate = ∑ i : Fin K, condEntropyBase B.base B.pmf (B.demand i) (B.genieCond i) := by rfl

/-- Genie-aided rate lower bound evaluated under a user ordering $\sigma \in \mathfrak{S}_K$. -/
def BroadcastModel.genieRatePerm (B : BroadcastModel (Fin K) X S Z) (σ : Equiv.Perm (Fin K)) : ℝ :=
  (B.reindex σ).genieRate

/-- Definitional unfolding of `BroadcastModel.genieRatePerm`. -/
lemma BroadcastModel.genieRatePerm_def (B : BroadcastModel (Fin K) X S Z)
    (σ : Equiv.Perm (Fin K)) : B.genieRatePerm σ = (B.reindex σ).genieRate := by rfl

/-- `B.genieRate` is nonnegative. -/
theorem BroadcastModel.genieRate_nonneg (B : BroadcastModel (Fin K) X S Z) : 0 ≤ B.genieRate :=
  Finset.sum_nonneg fun i _ ↦ condEntropyBase_nonneg B.base B.pmf (B.demand i) (B.genieCond i)

/-- `B.genieRatePerm σ` is nonnegative. -/
theorem BroadcastModel.genieRatePerm_nonneg (B : BroadcastModel (Fin K) X S Z)
    (σ : Equiv.Perm (Fin K)) : 0 ≤ B.genieRatePerm σ :=
  (B.reindex σ).genieRate_nonneg

/-- **Successive-refinement telescoping inequality for Proposition 2**:
$\sum_{i \in \mathrm{Fin}\,K} I_q(f_i; M \mid \mathcal{S}_{[i]}, f_{[i-1]}) \le H_q(M)$. -/
theorem BroadcastModel.sum_condMutualInfoBase_genieCond_le_entropyBase {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) (M : X → μ) :
    (∑ i : Fin K, condMutualInfoBase B.base B.pmf (B.demand i) M (B.genieCond i)) ≤
      entropyBase B.base B.pmf M := by
  let F : ℕ → ℝ := fun k ↦ condEntropyBase B.base B.pmf M (B.genieStage k)
  have hstep : ∀ i : Fin K,
      condMutualInfoBase B.base B.pmf (B.demand i) M (B.genieCond i) ≤ F i.1 - F (i.1 + 1) := by
    intro i
    rw [condMutualInfoBase_eq_right_sub_condEntropyBase]
    have hstage_eq : B.genieCond i = B.genieStage i.1 := rfl
    rw [hstage_eq]
    have hle : F (i.1 + 1) ≤
        condEntropyBase B.base B.pmf M (fun x ↦ (B.demand i x, B.genieStage i.1 x)) := by
      let proj : ((∀ j : {j : Fin K // j.1 ≤ i.1 + 1}, S j.1) ×
          (∀ j : {j : Fin K // j.1 < i.1 + 1}, Z j.1)) →
          Z i × ((∀ j : {j : Fin K // j.1 ≤ i.1}, S j.1) ×
            (∀ j : {j : Fin K // j.1 < i.1}, Z j.1)) :=
        fun st ↦ (st.2 ⟨i, Nat.lt_succ_self i.1⟩,
          (fun j ↦ st.1 ⟨j.1, Nat.le_succ_of_le j.2⟩, fun j ↦ st.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
      exact condEntropyBase_le_comp_right B.base B.pmf M (B.genieStage (i.1 + 1)) proj
    linarith
  have hsum_le : (∑ i : Fin K, condMutualInfoBase B.base B.pmf (B.demand i) M (B.genieCond i)) ≤
      ∑ i : Fin K, (F i.1 - F (i.1 + 1)) := Finset.sum_le_sum fun i _ ↦ hstep i
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ F k - F (k + 1)), Finset.sum_range_sub' F K] at hsum_le
  linarith [condEntropyBase_le_entropyBase B.base B.pmf M (B.genieStage 0),
    condEntropyBase_nonneg B.base B.pmf M (B.genieStage K)]

/-- Under `B.SatisfiesRecovery M`, $H_q(f_i \mid M, \mathcal{S}_{[i]}, f_{[i-1]}) = 0$. -/
theorem BroadcastModel.condEntropyBase_demand_genieCond_eq_zero {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) (i : Fin K) :
    condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.genieCond i x)) = 0 := by
  let proj : μ × ((∀ j : {j : Fin K // j ≤ i}, S j.1) ×
      (∀ j : {j : Fin K // j < i}, Z j.1)) → μ × S i := fun mg ↦ (mg.1, mg.2.1 ⟨i, le_rfl⟩)
  have hle : condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.genieCond i x)) ≤
      condEntropyBase B.base B.pmf (B.demand i) (fun x ↦ (M x, B.sideInfo i x)) :=
    condEntropyBase_le_comp_right B.base B.pmf (B.demand i) (fun x ↦ (M x, B.genieCond i x)) proj
  linarith [condEntropyBase_nonneg B.base B.pmf (B.demand i) (fun x ↦ (M x, B.genieCond i x)),
    (B.satisfiesRecovery_iff M).mp hM i]

/-- Under `B.SatisfiesRecovery M`, $I_q(f_i; M \mid \mathcal{S}_{[i]}, f_{[i-1]}) =
H_q(f_i \mid \mathcal{S}_{[i]}, f_{[i-1]})$. -/
theorem BroadcastModel.condMutualInfoBase_genieCond_eq_condEntropyBase {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) (i : Fin K) :
    condMutualInfoBase B.base B.pmf (B.demand i) M (B.genieCond i) =
      condEntropyBase B.base B.pmf (B.demand i) (B.genieCond i) := by
  rw [condMutualInfoBase_def, B.condEntropyBase_demand_genieCond_eq_zero hM i, sub_zero]

/-- **Proposition 2 (`\label{prop-genie}`, Eq. 16)**: single-letter genie-aided rate lower bound
$R_{\mathrm{Genie}} \le H_q(M)$. -/
theorem BroadcastModel.genieRate_le_entropyBase {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) {M : X → μ} (hM : B.SatisfiesRecovery M) :
    B.genieRate ≤ entropyBase B.base B.pmf M := by
  rw [BroadcastModel.genieRate_def]
  have hcongr : (∑ i : Fin K, condEntropyBase B.base B.pmf (B.demand i) (B.genieCond i)) =
      ∑ i : Fin K, condMutualInfoBase B.base B.pmf (B.demand i) M (B.genieCond i) :=
    Finset.sum_congr rfl fun i _ ↦ (B.condMutualInfoBase_genieCond_eq_condEntropyBase hM i).symm
  rw [hcongr]
  exact B.sum_condMutualInfoBase_genieCond_le_entropyBase M

/-- **Permuted Genie-Aided Lower Bound (Proposition 2, Eqs. 16–17)**:
$B.\mathrm{genieRatePerm}\,\sigma \le H_q(M)$. -/
theorem BroadcastModel.genieRatePerm_le_entropyBase {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) (σ : Equiv.Perm (Fin K))
    {M : X → μ} (hM : B.SatisfiesRecovery M) :
    B.genieRatePerm σ ≤ entropyBase B.base B.pmf M :=
  (B.reindex σ).genieRate_le_entropyBase ((B.satisfiesRecovery_reindex_iff σ M).mpr hM)

/-- Unnormalized $n$-block genie-aided lower bound:
$(B.\mathrm{blockModel}\,n).\mathrm{genieRatePerm}\,\sigma \le H_q(M)$. -/
theorem BroadcastModel.block_genieRatePerm_le_entropyBase {μ : Type*} [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) (n : ℕ) (σ : Equiv.Perm (Fin K))
    {M : (Fin n → X) → μ} (hM : B.SatisfiesBlockRecovery n M) :
    (B.blockModel n).genieRatePerm σ ≤ entropyBase B.base (B.blockModel n).pmf M := by
  simpa only [BroadcastModel.blockModel_base] using
    (B.blockModel n).genieRatePerm_le_entropyBase σ ((B.satisfiesBlockRecovery_iff n M).mp hM)

/-- **Additivity of the genie-aided bound on $n$ i.i.d. blocks**:
$(B.\mathrm{blockModel}\,n).\mathrm{genieRate} = n \cdot B.\mathrm{genieRate}$. -/
theorem BroadcastModel.block_genieRate_eq_mul [Finite X]
    (B : BroadcastModel (Fin K) X S Z) (n : ℕ) :
    (B.blockModel n).genieRate = (n : ℝ) * B.genieRate := by
  rw [BroadcastModel.genieRate_def, BroadcastModel.genieRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (Fin n → (∀ j : {j : Fin K // j ≤ i}, S j.1) ×
        (∀ j : {j : Fin K // j < i}, Z j.1)) ≃
      (∀ j : {j : Fin K // j ≤ i}, Fin n → S j.1) ×
        (∀ j : {j : Fin K // j < i}, Fin n → Z j.1) :=
    { toFun := fun g ↦ (fun j t ↦ (g t).1 j, fun j t ↦ (g t).2 j)
      invFun := fun fg t ↦ (fun j ↦ fg.1 j t, fun j ↦ fg.2 j t)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcomp : (B.blockModel n).genieCond i = e ∘ fun x t ↦ B.genieCond i (x t) := by
    funext x
    refine Prod.ext (funext fun j ↦ funext fun t ↦ B.blockModel_sideInfo n j.1 x t)
      (funext fun j ↦ funext fun t ↦ B.blockModel_demand n j.1 x t)
  have hdem : (B.blockModel n).demand i = fun x t ↦ B.demand i (x t) := by
    funext x t; exact B.blockModel_demand n i x t
  rw [B.blockModel_base n, B.blockModel_pmf n, hcomp, hdem,
    condEntropyBase_comp_right_of_injective B.base _ _ _ e.injective,
    condEntropyBase_pi_const_map]

/-- **Additivity of the permuted genie-aided bound on $n$ i.i.d. blocks**:
$(B.\mathrm{blockModel}\,n).\mathrm{genieRatePerm}\,\sigma =
n \cdot B.\mathrm{genieRatePerm}\,\sigma$. -/
theorem BroadcastModel.block_genieRatePerm_eq_mul [Finite X]
    (B : BroadcastModel (Fin K) X S Z) (n : ℕ) (σ : Equiv.Perm (Fin K)) :
    (B.blockModel n).genieRatePerm σ = (n : ℝ) * B.genieRatePerm σ := by
  rw [BroadcastModel.genieRatePerm_def, BroadcastModel.genieRatePerm_def,
    B.blockModel_reindex n σ, (B.reindex σ).block_genieRate_eq_mul n]

/-- **Normalized $n$-Block Genie-Aided Lower Bound (Proposition 2, Eq. 16)**:
for $n \ge 1$, any permutation $\sigma \in \mathfrak{S}_K$, and any $n$-block lossless message
`M : (Fin n → X) → μ`, $B.\mathrm{genieRatePerm}\,\sigma \le \frac{1}{n} H_q(M)$. -/
theorem BroadcastModel.genieRatePerm_le_block_entropyBase_div {μ : Type*} [Finite X] [Fintype μ]
    (B : BroadcastModel (Fin K) X S Z) {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin K))
    {M : (Fin n → X) → μ} (hM : B.SatisfiesBlockRecovery n M) :
    B.genieRatePerm σ ≤ entropyBase B.base (B.blockModel n).pmf M / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_pos, mul_comm, ← B.block_genieRatePerm_eq_mul n σ]
  exact B.block_genieRatePerm_le_entropyBase n σ hM

end
end GenieAidedBound

end Papers.arxiv_2502_13688
