module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16253.CharacteristicPoly

/-!
# The Bellman-Pareto Frontier and Necessary Constraints for Achievable Residual Vectors

This module formalizes the Bellman-Pareto (BP) frontier $\mathfrak{P}_{H,K}$ of the online
bookmaking game and its structural and algebraic properties under standard Lean axioms:
achievable residual vectors `AchievesResidualVec`, step-shifted vectors ${}^k v$
(`stepResidualVec`), lower bounds $v \succeq H \cdot \mathbf{1}_K$ and positivity of reduced ESPs,
optimal and normalized odds `optimalOdds` and `normalizedOdds`, vanishing $\mathcal{D}_{H,K}(v) = 0$
and strict positivity of proper reduced polynomials on $\mathfrak{P}_{H,K}$, validity
`optimalOdds H v ∈ openSimplex K`, and step invariance
$\mathcal{D}_{H-1,K}({}^k v) = \mathcal{D}_{H,K}(v)$.

## Main declarations

- `Papers.arxiv_2506_16253.AchievesResidualVec`,
  `Papers.arxiv_2506_16253.bellmanParetoFrontier`, `Papers.arxiv_2506_16253.stepResidualVec`,
  `Papers.arxiv_2506_16253.mem_bellmanParetoFrontier_one_iff`,
  `Papers.arxiv_2506_16253.mem_bellmanParetoFrontier_succ_iff`.
- `Papers.arxiv_2506_16253.constVec_le_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.constVec_lt_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.esp_deleteSet_pos_of_mem_bellmanParetoFrontier`.
- `Papers.arxiv_2506_16253.optimalOdds`, `Papers.arxiv_2506_16253.normalizedOdds`,
  `Papers.arxiv_2506_16253.firstAction_eq_optimalOdds_of_achievesResidualVec`,
  `Papers.arxiv_2506_16253.coord_eq_mul_denomVal_div_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.denomVal_eq_zero_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.denomVal_deleteSet_pos_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.not_mem_bellmanParetoFrontier_of_lt`,
  `Papers.arxiv_2506_16253.optimalOdds_mem_openSimplex_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.denomVal_sub_one_stepResidualVec_normalizedOdds`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.16253v1`)

- Section 3, Section 4.2 (`\label{sec:bpf}`,
  Lemma 14 `\label{lemma:main_lemma_in_conditions}`).
- Appendix C, Appendix E.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset

/-! ### 1. Bellman-Pareto Frontier and Step Residual Vectors -/

/-- A sequential bookmaker strategy $\Psi^H$ achieves residual vector $v \in \mathbb{R}^K$ if for
every decisive gambler bet sequence $q^H \in (\mathcal{E}_K)^H$, every final round index `hLast`,
and every outcome $k \in [K]$ with $q_{\mathrm{last}} = \mathbf{e}_k$,
$\sum_{h=1}^H \frac{q_h(k)}{r_h(k)} = v(k)$. -/
def AchievesResidualVec {K H : ℕ} (Ψ : BookmakerStrategy K H) (v : Fin K → ℝ) : Prop :=
  ∀ (q : Fin H → Fin K → ℝ), (∀ h : Fin H, q h ∈ stdBasis K) →
    ∀ (hLast : Fin H), (∀ h : Fin H, h ≤ hLast) →
      ∀ (k : Fin K), q hLast = basisVec K k →
        ∑ h : Fin H, q h k / oddsSeq Ψ q h k = v k

theorem achievesResidualVec_def {K H : ℕ} (Ψ : BookmakerStrategy K H) (v : Fin K → ℝ) :
    AchievesResidualVec Ψ v =
      (∀ (q : Fin H → Fin K → ℝ), (∀ h : Fin H, q h ∈ stdBasis K) →
        ∀ (hLast : Fin H), (∀ h : Fin H, h ≤ hLast) →
          ∀ (k : Fin K), q hLast = basisVec K k →
            ∑ h : Fin H, q h k / oddsSeq Ψ q h k = v k) := by rfl

@[simp, grind =]
theorem achievesResidualVec_iff {K H : ℕ} {Ψ : BookmakerStrategy K H} {v : Fin K → ℝ} :
    AchievesResidualVec Ψ v ↔
      ∀ (q : Fin H → Fin K → ℝ), (∀ h : Fin H, q h ∈ stdBasis K) →
        ∀ (hLast : Fin H), (∀ h : Fin H, h ≤ hLast) →
          ∀ (k : Fin K), q hLast = basisVec K k →
            ∑ h : Fin H, q h k / oddsSeq Ψ q h k = v k := by rfl

/-- At horizon $H + 1$, `AchievesResidualVec Ψ v` holds iff for every decisive bet sequence
$q \in (\mathcal{E}_K)^{H+1}$ with $q_{H+1} = \mathbf{e}_k$,
$\sum_{h=1}^{H+1} \frac{q_h(k)}{r_h(k)} = v(k)$. -/
theorem achievesResidualVec_succ_iff {K H : ℕ} {Ψ : BookmakerStrategy K (H + 1)} {v : Fin K → ℝ} :
    AchievesResidualVec Ψ v ↔
      ∀ (q : Fin (H + 1) → Fin K → ℝ), (∀ h, q h ∈ stdBasis K) →
        ∀ (k : Fin K), q (Fin.last H) = basisVec K k →
          ∑ h : Fin (H + 1), q h k / oddsSeq Ψ q h k = v k := by
  rw [achievesResidualVec_iff]
  refine ⟨fun hΨ q hq k hlast ↦ hΨ q hq (Fin.last H) Fin.le_last k hlast,
    fun hΨ q hq hLast hhLast k hlast ↦ ?_⟩
  obtain rfl : hLast = Fin.last H := le_antisymm (Fin.le_last hLast) (hhLast (Fin.last H))
  exact hΨ q hq k hlast

/-- If $\Psi^{H+1}$ equates `totalPayout s Ψ q k` to $L$ whenever $q_{H+1} = \mathbf{e}_k$, then
$\Psi^{H+1}$ achieves $L \cdot \mathbf{1}_K - s$. -/
theorem achievesResidualVec_of_totalPayout_eq {K H : ℕ} {s : Fin K → ℝ}
    {Ψ : BookmakerStrategy K (H + 1)} {L : ℝ}
    (h : ∀ (q : Fin (H + 1) → Fin K → ℝ), (∀ i, q i ∈ stdBasis K) →
      ∀ (k : Fin K), q (Fin.last H) = basisVec K k → totalPayout s Ψ q k = L) :
    AchievesResidualVec Ψ (constVec K L - s) := by
  rw [achievesResidualVec_succ_iff]; intro q hq k hlast
  have htot := h q hq k hlast; rw [totalPayout_def] at htot
  simp only [Pi.sub_apply, constVec_apply]; linarith

/-- A vector $v \in \mathbb{R}^K$ is $H$-achievable if some $H$-round strategy achieves $v$. -/
def IsAchievableResidualVec (H : ℕ) {K : ℕ} (v : Fin K → ℝ) : Prop :=
  ∃ Ψ : BookmakerStrategy K H, AchievesResidualVec Ψ v

theorem isAchievableResidualVec_def (H : ℕ) {K : ℕ} (v : Fin K → ℝ) :
    IsAchievableResidualVec H v = (∃ Ψ : BookmakerStrategy K H, AchievesResidualVec Ψ v) := by rfl

theorem isAchievableResidualVec_iff {H K : ℕ} {v : Fin K → ℝ} :
    IsAchievableResidualVec H v ↔ ∃ Ψ : BookmakerStrategy K H, AchievesResidualVec Ψ v := by rfl

/-- The Bellman-Pareto frontier
$\mathfrak{P}_{H,K} = \{v \in \mathbb{R}^K \mid v\text{ is }H\text{-achievable}\}$. -/
def bellmanParetoFrontier (H K : ℕ) : Set (Fin K → ℝ) := {v | IsAchievableResidualVec H v}

theorem bellmanParetoFrontier_def (H K : ℕ) :
    bellmanParetoFrontier H K = {v | IsAchievableResidualVec H v} := by rfl

@[simp, grind =]
theorem mem_bellmanParetoFrontier_iff {H K : ℕ} {v : Fin K → ℝ} :
    v ∈ bellmanParetoFrontier H K ↔
      ∃ Ψ : BookmakerStrategy K H, AchievesResidualVec Ψ v := by rfl

/-- The step-shifted residual vector ${}^k v = v - \mathbf{e}_k \oslash r \in \mathbb{R}^K$. -/
noncomputable def stepResidualVec {K : ℕ} (v r : Fin K → ℝ) (k : Fin K) : Fin K → ℝ :=
  v - vecDiv (basisVec K k) r

theorem stepResidualVec_def {K : ℕ} (v r : Fin K → ℝ) (k : Fin K) :
    stepResidualVec v r k = v - vecDiv (basisVec K k) r := by rfl

/-- Pointwise evaluation of ${}^k v$. -/
theorem stepResidualVec_apply {K : ℕ} (v r : Fin K → ℝ) (k i : Fin K) :
    stepResidualVec v r k i = if i = k then v i - 1 / r k else v i := by
  simp only [stepResidualVec, Pi.sub_apply, vecDiv_apply, basisVec_apply]
  split_ifs with h
  · subst h; ring
  · simp

@[simp]
theorem stepResidualVec_self {K : ℕ} (v r : Fin K → ℝ) (k : Fin K) :
    stepResidualVec v r k k = v k - 1 / r k := by simp [stepResidualVec_apply]

theorem stepResidualVec_ne {K : ℕ} (v r : Fin K → ℝ) {k i : Fin K} (h : i ≠ k) :
    stepResidualVec v r k i = v i := by simp [stepResidualVec_apply, h]

theorem stepResidualVec_eq_update {K : ℕ} (v r : Fin K → ℝ) (k : Fin K) :
    stepResidualVec v r k = Function.update v k (v k - 1 / r k) := by
  ext i; rw [stepResidualVec_apply, Function.update_apply]
  split_ifs with h <;> simp [h]

@[simp]
theorem deleteAt_stepResidualVec {K : ℕ} (v r : Fin K → ℝ) (k : Fin K) :
    deleteAt (stepResidualVec v r k) k = deleteAt v k := by
  rw [stepResidualVec_eq_update, deleteAt_update_self]

theorem deleteSet_stepResidualVec_of_mem {K : ℕ} (v r : Fin K → ℝ)
    {S : Finset (Fin K)} {k : Fin K} (hk : k ∈ S) :
    deleteSet (stepResidualVec v r k) S = deleteSet v S := by
  rw [stepResidualVec_eq_update, deleteSet_update_of_mem v hk]

/-- **Base-case ($H = 1$) characterization of `AchievesResidualVec`**: a $1$-round strategy with
initial odds $r \in \mathrm{Int}(\Delta^{K-1})$ achieves $v \in \mathbb{R}^K$ if and only if
$v(k) = 1 / r(k)$ for all $k \in [K]$. -/
theorem achievesResidualVec_one_cons_iff {K : ℕ} {r : Fin K → ℝ} (hr : r ∈ openSimplex K)
    {next : (Fin K → ℝ) → BookmakerStrategy K 0} {v : Fin K → ℝ} :
    AchievesResidualVec (.cons r hr next) v ↔ ∀ k : Fin K, v k = 1 / r k := by
  rw [achievesResidualVec_succ_iff]
  constructor
  · intro h k
    have hq := h (fun _ ↦ basisVec K k) (fun _ ↦ basisVec_mem_stdBasis K k) k rfl
    simpa [Fin.sum_univ_one] using hq.symm
  · intro h q _ k hlast
    have h0 : q 0 = basisVec K k := hlast
    simp [h0, h k]

/-- **Base-case ($H = 1$) characterization of the Bellman-Pareto frontier $\mathfrak{P}_{1,K}$**:
$v \in \mathfrak{P}_{1,K}$ if and only if there exists $r \in \mathrm{Int}(\Delta^{K-1})$ such that
$v(k) = 1 / r(k)$ for all $k \in [K]$. -/
theorem mem_bellmanParetoFrontier_one_iff {K : ℕ} {v : Fin K → ℝ} :
    v ∈ bellmanParetoFrontier 1 K ↔ ∃ r ∈ openSimplex K, ∀ k : Fin K, v k = 1 / r k := by
  rw [mem_bellmanParetoFrontier_iff]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    cases Ψ with
    | cons r hr next =>
      exact ⟨r, hr, (achievesResidualVec_one_cons_iff hr).mp hΨ⟩
  · rintro ⟨r, hr, hv⟩
    exact ⟨.cons r hr (fun _ ↦ .nil), (achievesResidualVec_one_cons_iff hr).mpr hv⟩

/-- **Inductive ($H + 1$) characterization of `AchievesResidualVec`**: for $1 \le H$, a strategy
`.cons r hr next` achieves $v \in \mathbb{R}^K$ over $H + 1$ rounds if and only if for every first
gambler bet $\mathbf{e}_k$ ($k \in [K]$), the continuation strategy `next (basisVec K k)` achieves
the step-shifted residual vector ${}^k v$ over the remaining $H$ rounds. -/
theorem achievesResidualVec_cons_iff {K H : ℕ} (hH : 1 ≤ H) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) {next : (Fin K → ℝ) → BookmakerStrategy K H} {v : Fin K → ℝ} :
    AchievesResidualVec (.cons r hr next) v ↔
      ∀ k : Fin K, AchievesResidualVec (next (basisVec K k)) (stepResidualVec v r k) := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH
  rw [achievesResidualVec_succ_iff]
  simp_rw [achievesResidualVec_succ_iff]
  constructor
  · intro hΨ j q' hq' k hlast'
    let q : Fin (H' + 1 + 1) → Fin K → ℝ := Fin.cons (basisVec K j) q'
    have hq_mem : ∀ h : Fin (H' + 1 + 1), q h ∈ stdBasis K :=
      Fin.cases (basisVec_mem_stdBasis K j) hq'
    have hq_last : q (Fin.last (H' + 1)) = basisVec K k := by
      have hcons : q (Fin.last H').succ = q' (Fin.last H') :=
        Fin.cons_succ (α := fun _ ↦ Fin K → ℝ) (basisVec K j) q' (Fin.last H')
      exact hcons.trans hlast'
    have hsum := hΨ q hq_mem k hq_last
    rw [Fin.sum_univ_succ] at hsum
    simp only [q, Fin.cons_zero, oddsSeq_cons_zero, Fin.cons_succ, oddsSeq_cons_succ,
      Fin.tail_cons] at hsum
    rw [stepResidualVec_def, Pi.sub_apply, vecDiv_apply]
    linarith
  · intro hnext q hq k hlast
    obtain ⟨j, hj⟩ := mem_stdBasis_iff.mp (hq 0)
    have hq0 : q 0 = basisVec K j := hj.symm
    have htail_mem : ∀ h : Fin (H' + 1), Fin.tail q h ∈ stdBasis K := fun h ↦ hq h.succ
    have htail_last : Fin.tail q (Fin.last H') = basisVec K k := hlast
    have hsum := hnext j (Fin.tail q) htail_mem k htail_last
    rw [Fin.sum_univ_succ]
    simp only [oddsSeq_cons_zero, oddsSeq_cons_succ, hq0]
    have htail_apply : ∀ i : Fin (H' + 1), q i.succ = Fin.tail q i := fun _ ↦ rfl
    simp_rw [htail_apply]
    rw [hsum, stepResidualVec_def, Pi.sub_apply, vecDiv_apply]
    ring

/-- **Recursive ($H + 1$) characterization of the Bellman-Pareto frontier
$\mathfrak{P}_{H+1,K}$**: for $1 \le H$, $v \in \mathfrak{P}_{H+1,K}$ if and only if there exists
$r \in \mathrm{Int}(\Delta^{K-1})$ such that ${}^k v \in \mathfrak{P}_{H,K}$ for all $k \in [K]$. -/
theorem mem_bellmanParetoFrontier_succ_iff {K H : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ} :
    v ∈ bellmanParetoFrontier (H + 1) K ↔
      ∃ r ∈ openSimplex K, ∀ k : Fin K, stepResidualVec v r k ∈ bellmanParetoFrontier H K := by
  rw [mem_bellmanParetoFrontier_iff]
  simp_rw [mem_bellmanParetoFrontier_iff]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    cases Ψ with
    | cons r hr next =>
      rw [achievesResidualVec_cons_iff hH hr] at hΨ
      exact ⟨r, hr, fun k ↦ ⟨next (basisVec K k), hΨ k⟩⟩
  · rintro ⟨r, hr, hnext⟩
    have hK : 1 ≤ K := one_le_of_mem_openSimplex hr
    let k₀ : Fin K := ⟨0, by omega⟩
    let next : (Fin K → ℝ) → BookmakerStrategy K H := fun q₀ ↦
      if h : ∃ j : Fin K, basisVec K j = q₀ then (hnext h.choose).choose else (hnext k₀).choose
    refine ⟨.cons r hr next, (achievesResidualVec_cons_iff hH hr).mpr fun k ↦ ?_⟩
    have hnext_eq : next (basisVec K k) = (hnext k).choose := by
      dsimp only [next]
      split_ifs with hex
      · rw [basisVec_injective K hex.choose_spec]
      · exact False.elim (hex ⟨k, rfl⟩)
    rw [hnext_eq]
    exact (hnext k).choose_spec

/-! ### 2. Lower Bounds on Achievable Vectors and Positivity of ESPs -/

/-- **Coordinate lower bound on $H$-achievable vectors**: for $1 \le H$, every
$v \in \mathfrak{P}_{H,K}$ satisfies $v(k) \ge H$ for all $k \in [K]$. -/
theorem le_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    (H : ℝ) ≤ v k := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH
  rcases hv with ⟨Ψ, hΨ⟩
  rw [achievesResidualVec_succ_iff] at hΨ
  let q : Fin (H' + 1) → Fin K → ℝ := fun _ ↦ basisVec K k
  have hsum := hΨ q (fun _ ↦ basisVec_mem_stdBasis K k) k rfl
  rw [← hsum]
  have hterm : ∀ h : Fin (H' + 1), (1 : ℝ) ≤ q h k / oddsSeq Ψ q h k := by
    intro h
    dsimp [q]
    rw [basisVec_self]
    obtain ⟨hmem_pos, hmem_sum⟩ := mem_openSimplex_iff.mp (oddsSeq_mem_openSimplex Ψ q h)
    have hle1 : oddsSeq Ψ q h k ≤ 1 := by
      rw [← hmem_sum]
      exact single_le_sum (fun i _ ↦ (hmem_pos i).le) (mem_univ k)
    exact one_le_one_div (hmem_pos k) hle1
  calc
    ((H' + 1 : ℕ) : ℝ) = ∑ _ : Fin (H' + 1), (1 : ℝ) := by simp
    _ ≤ ∑ h : Fin (H' + 1), q h k / oddsSeq Ψ q h k := sum_le_sum fun h _ ↦ hterm h

/-- **Vector lower bound on $H$-achievable vectors**: for $1 \le H$, every
$v \in \mathfrak{P}_{H,K}$ satisfies $v \succeq H \cdot \mathbf{1}_K$. -/
theorem constVec_le_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    (hv : v ∈ bellmanParetoFrontier H K) :
    constVec K (H : ℝ) ≤ v :=
  fun k ↦ by rw [constVec_apply]; exact le_of_mem_bellmanParetoFrontier hH hv k

/-- Every coordinate $v(k)$ of a vector $v \in \mathfrak{P}_{H,K}$ ($1 \le H$) is strictly
positive. -/
theorem pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    0 < v k := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le hHpos (le_of_mem_bellmanParetoFrontier hH hv k)

/-- On $\mathbb{R}^1$, a vector $r$ belongs to $\mathrm{Int}(\Delta^0)$ if and only if
$r = \mathbf{1}_1$. -/
theorem mem_openSimplex_one_iff {r : Fin 1 → ℝ} :
    r ∈ openSimplex 1 ↔ r = constVec 1 1 := by
  rw [mem_openSimplex_iff]
  constructor
  · rintro ⟨_, hsum⟩
    ext i
    fin_cases i
    simpa [Fin.sum_univ_one] using hsum
  · rintro rfl
    exact ⟨fun _ ↦ by simp, by simp⟩

/-- When $K = 1$ and $1 \le H$, $\mathfrak{P}_{H,1} = \{H \cdot \mathbf{1}_1\}$. -/
theorem mem_bellmanParetoFrontier_one_right_iff {H : ℕ} (hH : 1 ≤ H) {v : Fin 1 → ℝ} :
    v ∈ bellmanParetoFrontier H 1 ↔ v = constVec 1 (H : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hH
  induction n generalizing v with
  | zero =>
    rw [Nat.zero_add, mem_bellmanParetoFrontier_one_iff]
    constructor
    · rintro ⟨r, hr, hv⟩
      rw [mem_openSimplex_one_iff] at hr
      ext k; fin_cases k
      simp [hv 0, hr]
    · rintro rfl
      refine ⟨constVec 1 1, mem_openSimplex_one_iff.mpr rfl, fun k ↦ ?_⟩
      fin_cases k; simp
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := by omega
    rw [mem_bellmanParetoFrontier_succ_iff hn1]
    constructor
    · rintro ⟨r, hr, hstep⟩
      rw [mem_openSimplex_one_iff] at hr
      have h0 := (ih hn1 (v := stepResidualVec v r 0)).mp (hstep 0)
      ext k; fin_cases k
      have h0' := congrFun h0 0
      simp only [stepResidualVec_self, hr, constVec_apply, div_one, Nat.cast_add,
        Nat.cast_one] at h0' ⊢
      change v 0 = _
      linarith
    · rintro rfl
      refine ⟨constVec 1 1, mem_openSimplex_one_iff.mpr rfl, fun k ↦ ?_⟩
      fin_cases k
      rw [ih hn1]
      ext i; fin_cases i
      simp only [stepResidualVec_self, constVec_apply, div_one, Nat.cast_add, Nat.cast_one]
      ring

/-- **Strict coordinate lower bound on $H$-achievable vectors for $K \ge 2$**: if $1 \le H$ and
$2 \le K$, every $v \in \mathfrak{P}_{H,K}$ satisfies $v(k) > H$ for all $k \in [K]$. -/
theorem lt_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 2 ≤ K) {v : Fin K → ℝ}
    (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    (H : ℝ) < v k := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH
  rcases hv with ⟨Ψ, hΨ⟩
  rw [achievesResidualVec_succ_iff] at hΨ
  let q : Fin (H' + 1) → Fin K → ℝ := fun _ ↦ basisVec K k
  have hsum := hΨ q (fun _ ↦ basisVec_mem_stdBasis K k) k rfl
  rw [← hsum]
  have hterm : ∀ h : Fin (H' + 1), (1 : ℝ) < q h k / oddsSeq Ψ q h k := by
    intro h
    dsimp [q]
    rw [basisVec_self]
    obtain ⟨hmem_pos, hmem_sum⟩ := mem_openSimplex_iff.mp (oddsSeq_mem_openSimplex Ψ q h)
    have hcard : 1 < Fintype.card (Fin K) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard k
    have hlt1 : oddsSeq Ψ q h k < 1 := by
      rw [← hmem_sum, ← add_sum_erase univ _ (mem_univ k)]
      have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hj, mem_univ j⟩
      have hpos_erase : 0 < ∑ i ∈ univ.erase k, oddsSeq Ψ q h i :=
        sum_pos (fun i _ ↦ hmem_pos i) ⟨j, hj_mem⟩
      linarith
    exact one_lt_one_div (hmem_pos k) hlt1
  have hne : (univ : Finset (Fin (H' + 1))).Nonempty := ⟨0, mem_univ 0⟩
  calc
    ((H' + 1 : ℕ) : ℝ) = ∑ _ : Fin (H' + 1), (1 : ℝ) := by simp
    _ < ∑ h : Fin (H' + 1), q h k / oddsSeq Ψ q h k :=
      sum_lt_sum_of_nonempty hne fun h _ ↦ hterm h

/-- **Strict vector lower bound on $H$-achievable vectors for $K \ge 2$**: if $1 \le H$ and
$2 \le K$, every $v \in \mathfrak{P}_{H,K}$ satisfies $v \succ H \cdot \mathbf{1}_K$. -/
theorem constVec_lt_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 2 ≤ K)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    constVec K (H : ℝ) < v :=
  Pi.lt_def.mpr ⟨constVec_le_of_mem_bellmanParetoFrontier hH hv, ⟨0, by omega⟩, by
    rw [constVec_apply]; exact lt_of_mem_bellmanParetoFrontier hH hK hv ⟨0, by omega⟩⟩

theorem esp_deleteSet_pos {m K : ℕ} {v : Fin K → ℝ} (hv : ∀ k, 0 < v k)
    (S : Finset (Fin K)) (hm : m ≤ K - S.card) :
    0 < esp m (deleteSet v S) :=
  esp_pos hm fun i ↦ by rw [deleteSet_apply]; exact hv (deleteSetEmb S i)

/-- **Positivity of reduced elementary symmetric polynomials on $\mathfrak{P}_{H,K}$**: for
$1 \le H$, $v \in \mathfrak{P}_{H,K}$, and $S \subseteq [K]$,
$\sigma_{K-|S|}(v^{\setminus S}) > 0$. -/
theorem esp_deleteSet_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (S : Finset (Fin K)) :
    0 < esp (K - S.card) (deleteSet v S) :=
  esp_deleteSet_pos (pos_of_mem_bellmanParetoFrontier hH hv) S le_rfl

/-- **Positivity of single-index deleted ESPs on $\mathfrak{P}_{H,K}$**: for $1 \le H$,
$v \in \mathfrak{P}_{H,K}$, and $k \in [K]$, $\sigma_{K-1}(v^{\setminus k}) > 0$. -/
theorem esp_deleteAt_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    0 < esp (K - 1) (deleteAt v k) := by
  have hcard : ({k} : Finset (Fin K)).card = 1 := card_singleton k
  rw [← esp_deleteSet_singleton, ← hcard]
  exact esp_deleteSet_pos_of_mem_bellmanParetoFrontier hH hv {k}

/-- **Positivity of $\sigma_K(v)$ on $\mathfrak{P}_{H,K}$**: for $1 \le H$ and
$v \in \mathfrak{P}_{H,K}$, $\sigma_K(v) > 0$. -/
theorem esp_self_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    0 < esp K v :=
  esp_pos le_rfl (pos_of_mem_bellmanParetoFrontier hH hv)

/-! ### 3. Optimal Odds Formula and Necessary Constraints for Achievable Vectors -/

/-- The bookmaker's optimal probability odds vector
$r(k) = \frac{\mathcal{D}_{H-1,K-1}(v^{\setminus k})}{\mathcal{D}_{H-1,K}(v)}$ associated with a
residual vector $v \in \mathbb{R}^K$ at horizon $H$. -/
noncomputable def optimalOdds (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) : ℝ :=
  denomVal (H - 1) (K - 1) (deleteAt v k) / denomVal (H - 1) K v

theorem optimalOdds_def (H : ℕ) {K : ℕ} (v : Fin K → ℝ) :
    optimalOdds H v =
      fun k ↦ denomVal (H - 1) (K - 1) (deleteAt v k) / denomVal (H - 1) K v := by rfl

@[simp, grind =]
theorem optimalOdds_apply (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    optimalOdds H v k = denomVal (H - 1) (K - 1) (deleteAt v k) / denomVal (H - 1) K v := by rfl

/-- Sum-normalized odds vector $r(k) = \mathcal{D}_{H-1,K-1}(v^{\setminus k}) /
\sum_{j=1}^K \mathcal{D}_{H-1,K-1}(v^{\setminus j})$, which coincides with `optimalOdds H v`
whenever $\mathcal{D}_{H,K}(v) = 0$ and remains in $\mathrm{Int}(\Delta^{K-1})$ under approximate
root-finding. -/
noncomputable def normalizedOdds (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) : ℝ :=
  denomVal (H - 1) (K - 1) (deleteAt v k) /
    ∑ j : Fin K, denomVal (H - 1) (K - 1) (deleteAt v j)

@[simp, grind =]
theorem normalizedOdds_apply (H : ℕ) {K : ℕ} (v : Fin K → ℝ) (k : Fin K) :
    normalizedOdds H v k =
      denomVal (H - 1) (K - 1) (deleteAt v k) /
        ∑ j : Fin K, denomVal (H - 1) (K - 1) (deleteAt v j) := by rfl

private lemma bp_step1_zero {K : ℕ} {r : Fin K → ℝ} (hr : r ∈ openSimplex K)
    {next : (Fin K → ℝ) → BookmakerStrategy K 0} {v : Fin K → ℝ}
    (hΨ : AchievesResidualVec (.cons r hr next) v) :
    (∀ k : Fin K, 0 < denomVal 0 (K - 1) (deleteAt v k)) ∧
      (∀ k : Fin K, denomVal 0 (K - 1) (deleteAt v k) = r k * denomVal 0 K v) ∧
      (∀ k : Fin K, r k = optimalOdds 1 v k) := by
  have hv_mem : v ∈ bellmanParetoFrontier 1 K := ⟨.cons r hr next, hΨ⟩
  have hv_eq : ∀ k : Fin K, v k = 1 / r k := (achievesResidualVec_one_cons_iff hr).mp hΨ
  have hpos : ∀ k : Fin K, 0 < denomVal 0 (K - 1) (deleteAt v k) := fun k ↦ by
    rw [denomVal_zero_left]
    exact esp_deleteAt_pos_of_mem_bellmanParetoFrontier le_rfl hv_mem k
  have hmul : ∀ k : Fin K, denomVal 0 (K - 1) (deleteAt v k) = r k * denomVal 0 K v := fun k ↦ by
    rw [denomVal_zero_left, denomVal_zero_left, esp_self_eq_mul_esp_deleteAt v k, hv_eq k]
    have hrk : r k ≠ 0 := ((mem_openSimplex_iff.mp hr).1 k).ne'
    field_simp
  refine ⟨hpos, hmul, fun k ↦ ?_⟩
  rw [optimalOdds_apply, Nat.sub_self, hmul k]
  have hD0_ne : denomVal 0 K v ≠ 0 := by
    intro h0
    have := hpos k
    rw [hmul k, h0, mul_zero] at this
    exact lt_irrefl 0 this
  exact (mul_div_cancel_right₀ (r k) hD0_ne).symm

private lemma bp_step1_succ {m K : ℕ}
    (h_prev : ∀ {w : Fin K → ℝ}, w ∈ bellmanParetoFrontier (m + 1) K →
      denomVal (m + 1) K w = 0 ∧
        ∀ (I : Finset (Fin K)), I.Nonempty → 0 < denomVal (m + 1) (K - I.card) (deleteSet w I))
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K)
    {next : (Fin K → ℝ) → BookmakerStrategy K (m + 1)} {v : Fin K → ℝ}
    (hΨ : AchievesResidualVec (.cons r hr next) v) :
    (∀ k : Fin K, 0 < denomVal (m + 1) (K - 1) (deleteAt v k)) ∧
      (∀ k : Fin K, denomVal (m + 1) (K - 1) (deleteAt v k) = r k * denomVal (m + 1) K v) ∧
      (∀ k : Fin K, r k = optimalOdds (m + 2) v k) := by
  have hH : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hstep : ∀ k : Fin K, stepResidualVec v r k ∈ bellmanParetoFrontier (m + 1) K :=
    fun k ↦ ⟨next (basisVec K k), (achievesResidualVec_cons_iff hH hr).mp hΨ k⟩
  have hpos : ∀ k : Fin K, 0 < denomVal (m + 1) (K - 1) (deleteAt v k) := fun k ↦ by
    rw [← deleteAt_stepResidualVec v r k, ← denomVal_deleteSet_singleton]
    exact (h_prev (hstep k)).2 {k} (singleton_nonempty k)
  have hmul : ∀ k : Fin K,
      denomVal (m + 1) (K - 1) (deleteAt v k) = r k * denomVal (m + 1) K v := fun k ↦ by
    have hzero : denomVal (m + 1) K (stepResidualVec v r k) = 0 := (h_prev (hstep k)).1
    have hrec1 := denomVal_recurrence hH (stepResidualVec v r k) k
    have hrec2 := denomVal_recurrence hH v k
    rw [hzero, stepResidualVec_self, deleteAt_stepResidualVec, Nat.add_sub_cancel] at hrec1
    rw [Nat.add_sub_cancel] at hrec2
    have hrk : r k ≠ 0 := ((mem_openSimplex_iff.mp hr).1 k).ne'
    have hdiff : denomVal (m + 1) K v - denomVal (m + 1) (K - 1) (deleteAt v k) / r k = 0 := by
      calc
        denomVal (m + 1) K v - denomVal (m + 1) (K - 1) (deleteAt v k) / r k
          = (v k - 1 / r k) * denomVal (m + 1) (K - 1) (deleteAt v k) -
              ((m + 1 : ℕ) : ℝ) * denomVal m (K - 1) (deleteAt v k) := by
            rw [hrec2]; ring
        _ = 0 := hrec1.symm
    have hdiv : denomVal (m + 1) (K - 1) (deleteAt v k) / r k = denomVal (m + 1) K v := by
      linarith
    rw [← hdiv, mul_div_cancel₀ _ hrk]
  refine ⟨hpos, hmul, fun k ↦ ?_⟩
  rw [optimalOdds_apply, show m + 2 - 1 = m + 1 by omega, hmul k]
  have hD_ne : denomVal (m + 1) K v ≠ 0 := by
    intro h0
    have := hpos k
    rw [hmul k, h0, mul_zero] at this
    exact lt_irrefl 0 this
  exact (mul_div_cancel_right₀ (r k) hD_ne).symm

private lemma bp_joint_induction (n : ℕ) :
    ∀ {K : ℕ} {v : Fin K → ℝ}, v ∈ bellmanParetoFrontier (n + 1) K →
      denomVal (n + 1) K v = 0 ∧
        ∀ (I : Finset (Fin K)), I.Nonempty →
          0 < denomVal (n + 1) (K - I.card) (deleteSet v I) := by
  induction n with
  | zero =>
    intro K v hv
    rcases hv with ⟨Ψ, hΨ⟩
    cases Ψ with
    | cons r hr next =>
      have hv_mem : v ∈ bellmanParetoFrontier 1 K := ⟨.cons r hr next, hΨ⟩
      have h1 := bp_step1_zero hr hΨ
      have hsum : ∑ k : Fin K, denomVal 0 (K - 1) (deleteAt v k) = denomVal 0 K v := by
        simp_rw [h1.2.1]
        rw [← sum_mul, (mem_openSimplex_iff.mp hr).2, one_mul]
      have hsum_sub := sum_denomVal_deleteAt 0 K v
      have hD1_zero : denomVal 1 K v = 0 := by linarith
      refine ⟨hD1_zero, ?_⟩
      have hnonneg : ∀ (I : Finset (Fin K)),
          0 ≤ denomVal 1 (K - I.card) (deleteSet v I) ∧
            (I.Nonempty → 0 < denomVal 1 (K - I.card) (deleteSet v I)) := by
        intro I
        induction I using Finset.induction_on with
        | empty =>
          rw [denomVal_deleteSet_empty, hD1_zero]
          exact ⟨le_rfl, fun hne ↦ (not_nonempty_empty hne).elim⟩
        | @insert k S hk ih =>
          have hrec := denomVal_deleteSet_recurrence le_rfl v S hk
          rw [Nat.sub_self, Nat.cast_one, one_mul] at hrec
          have hesp_pos : 0 < denomVal 0 (K - (insert k S).card) (deleteSet v (insert k S)) := by
            rw [denomVal_zero_left]
            exact esp_deleteSet_pos_of_mem_bellmanParetoFrontier le_rfl hv_mem (insert k S)
          have hvk_pos : 0 < v k := pos_of_mem_bellmanParetoFrontier le_rfl hv_mem k
          have hmul_pos :
              0 < v k * denomVal 1 (K - (insert k S).card) (deleteSet v (insert k S)) := by
            have := ih.1
            linarith
          have hpos_ins :
              0 < denomVal 1 (K - (insert k S).card) (deleteSet v (insert k S)) :=
            pos_of_mul_pos_right hmul_pos hvk_pos.le
          exact ⟨hpos_ins.le, fun _ ↦ hpos_ins⟩
      exact fun I hI ↦ (hnonneg I).2 hI
  | succ m ih =>
    intro K v hv
    rcases hv with ⟨Ψ, hΨ⟩
    cases Ψ with
    | cons r hr next =>
      have hH : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hH1 : 1 ≤ m + 2 := by omega
      have hv_mem : v ∈ bellmanParetoFrontier (m + 2) K := ⟨.cons r hr next, hΨ⟩
      have h1 := bp_step1_succ ih hr hΨ
      have hsum : ∑ k : Fin K, denomVal (m + 1) (K - 1) (deleteAt v k) = denomVal (m + 1) K v := by
        simp_rw [h1.2.1]
        rw [← sum_mul, (mem_openSimplex_iff.mp hr).2, one_mul]
      have hsum_sub := sum_denomVal_deleteAt (m + 1) K v
      have hD_zero : denomVal (m + 2) K v = 0 := by linarith
      refine ⟨hD_zero, ?_⟩
      have hstep : ∀ k : Fin K, stepResidualVec v r k ∈ bellmanParetoFrontier (m + 1) K :=
        fun k ↦ ⟨next (basisVec K k), (achievesResidualVec_cons_iff hH hr).mp hΨ k⟩
      have hnonneg : ∀ (I : Finset (Fin K)),
          0 ≤ denomVal (m + 2) (K - I.card) (deleteSet v I) ∧
            (I.Nonempty → 0 < denomVal (m + 2) (K - I.card) (deleteSet v I)) := by
        intro I
        induction I using Finset.induction_on with
        | empty =>
          rw [denomVal_deleteSet_empty, hD_zero]
          exact ⟨le_rfl, fun hne ↦ (not_nonempty_empty hne).elim⟩
        | @insert k S hk ihS =>
          have hrec := denomVal_deleteSet_recurrence hH1 v S hk
          rw [show m + 2 - 1 = m + 1 by omega] at hrec
          have hprev_pos :
              0 < denomVal (m + 1) (K - (insert k S).card) (deleteSet v (insert k S)) := by
            rw [← deleteSet_stepResidualVec_of_mem v r (mem_insert_self k S)]
            exact (ih (hstep k)).2 (insert k S) (insert_nonempty k S)
          have hvk_pos : 0 < v k := pos_of_mem_bellmanParetoFrontier hH1 hv_mem k
          have hH_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have hmul_pos :
              0 < v k * denomVal (m + 2) (K - (insert k S).card) (deleteSet v (insert k S)) := by
            have := ihS.1
            have := mul_pos hH_pos hprev_pos
            linarith
          have hpos_ins :
              0 < denomVal (m + 2) (K - (insert k S).card) (deleteSet v (insert k S)) :=
            pos_of_mul_pos_right hmul_pos hvk_pos.le
          exact ⟨hpos_ins.le, fun _ ↦ hpos_ins⟩
      exact fun I hI ↦ (hnonneg I).2 hI

/-- **Uniqueness of the bookmaker's first action on $\mathfrak{P}_{H+1,K}$**: if a strategy
`.cons r hr next` achieves $v \in \mathbb{R}^K$ over $H + 1$ rounds, then
$r(k) = \frac{\mathcal{D}_{H,K-1}(v^{\setminus k})}{\mathcal{D}_{H,K}(v)}$ for every $k \in [K]$. -/
theorem firstAction_eq_optimalOdds_of_achievesResidualVec {H K : ℕ} {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) {next : (Fin K → ℝ) → BookmakerStrategy K H} {v : Fin K → ℝ}
    (hΨ : AchievesResidualVec (.cons r hr next) v) (k : Fin K) :
    r k = optimalOdds (H + 1) v k := by
  cases H with
  | zero => exact (bp_step1_zero hr hΨ).2.2 k
  | succ m => exact (bp_step1_succ (bp_joint_induction m) hr hΨ).2.2 k

/-- **Vanishing of $\mathcal{D}_{H,K}$ on the Bellman-Pareto frontier**: for $1 \le H$, every
$v \in \mathfrak{P}_{H,K}$ satisfies $\mathcal{D}_{H,K}(v) = 0$. -/
theorem denomVal_eq_zero_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    denomVal H K v = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hH
  exact (bp_joint_induction n hv).1

/-- **Strict positivity of proper reduced denominator polynomials on $\mathfrak{P}_{H,K}$**: for
$1 \le H$, $v \in \mathfrak{P}_{H,K}$, and any nonempty index subset $I \subseteq [K]$,
$\mathcal{D}_{H,K-|I|}(v^{\setminus I}) > 0$. -/
theorem denomVal_deleteSet_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) {I : Finset (Fin K)}
    (hI : I.Nonempty) :
    0 < denomVal H (K - I.card) (deleteSet v I) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hH
  exact (bp_joint_induction n hv).2 I hI

/-- **Strict positivity of single-index deleted denominator polynomials on $\mathfrak{P}_{H,K}$**:
for $1 \le H$, $v \in \mathfrak{P}_{H,K}$, and $k \in [K]$,
$\mathcal{D}_{H,K-1}(v^{\setminus k}) > 0$. -/
theorem denomVal_deleteAt_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    0 < denomVal H (K - 1) (deleteAt v k) := by
  rw [← denomVal_deleteSet_singleton]
  exact denomVal_deleteSet_pos_of_mem_bellmanParetoFrontier hH hv (singleton_nonempty k)

/-- **Coordinate determination on $\mathfrak{P}_{H,K}$ (in terms of $\mathcal{N}_{H,K-1}$)**: for
$1 \le H$, $v \in \mathfrak{P}_{H,K}$, and $k \in [K]$,
$v(k) = \frac{\mathcal{N}_{H,K-1}(v^{\setminus k})}{\mathcal{D}_{H,K-1}(v^{\setminus k})}$. -/
theorem coord_eq_numVal_div_denomVal_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    v k = numVal H (K - 1) (deleteAt v k) / denomVal H (K - 1) (deleteAt v k) := by
  have hrec := denomVal_recurrence_numVal hH v k
  have hzero := denomVal_eq_zero_of_mem_bellmanParetoFrontier hH hv
  have hpos := denomVal_deleteAt_pos_of_mem_bellmanParetoFrontier hH hv k
  rw [eq_div_iff hpos.ne']
  linarith

/-- **Coordinate determination on $\mathfrak{P}_{H,K}$**: for $1 \le H$,
$v \in \mathfrak{P}_{H,K}$, and $k \in [K]$,
$v(k) = H \cdot \mathcal{D}_{H-1,K-1}(v^{\setminus k}) / \mathcal{D}_{H,K-1}(v^{\setminus k})$. -/
theorem coord_eq_mul_denomVal_div_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    v k = ((H : ℝ) * denomVal (H - 1) (K - 1) (deleteAt v k)) /
      denomVal H (K - 1) (deleteAt v k) := by
  rw [← numVal_def]
  exact coord_eq_numVal_div_denomVal_of_mem_bellmanParetoFrontier hH hv k

/-- **Strict positivity of $\mathcal{D}_{H,K}(u)$ above $\mathfrak{P}_{H,K}$**: for $1 \le H$,
$v \in \mathfrak{P}_{H,K}$, and $u \succ v$, $\mathcal{D}_{H,K}(u) > 0$. -/
theorem denomVal_pos_of_mem_bellmanParetoFrontier_of_lt {H K : ℕ} (hH : 1 ≤ H)
    {v u : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (hvu : v < u) :
    0 < denomVal H K u :=
  denomVal_pos_of_gt hH (denomVal_eq_zero_of_mem_bellmanParetoFrontier hH hv)
    (fun _ hI ↦ denomVal_deleteSet_pos_of_mem_bellmanParetoFrontier hH hv hI) hvu

/-- **Pareto trade-off on $\mathfrak{P}_{H,K}$ (upper exclusion)**: if $1 \le H$,
$v \in \mathfrak{P}_{H,K}$, and $v \prec u$, then $u \notin \mathfrak{P}_{H,K}$. -/
theorem not_mem_bellmanParetoFrontier_of_lt {H K : ℕ} (hH : 1 ≤ H)
    {v u : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (hvu : v < u) :
    u ∉ bellmanParetoFrontier H K := fun hu ↦ by
  linarith [denomVal_pos_of_mem_bellmanParetoFrontier_of_lt hH hv hvu,
    denomVal_eq_zero_of_mem_bellmanParetoFrontier hH hu]

/-- **Pareto trade-off on $\mathfrak{P}_{H,K}$ (lower exclusion)**: if $1 \le H$,
$v \in \mathfrak{P}_{H,K}$, and $u \prec v$, then $u \notin \mathfrak{P}_{H,K}$. -/
theorem not_mem_bellmanParetoFrontier_of_gt {H K : ℕ} (hH : 1 ≤ H)
    {v u : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (huv : u < v) :
    u ∉ bellmanParetoFrontier H K :=
  fun hu ↦ not_mem_bellmanParetoFrontier_of_lt hH hu huv hv

/-! ### 4. Validity of the Optimal Odds Vector and Step Polynomial Invariance -/

/-- **Reduced denominator sum identity on $\mathfrak{P}_{H,K}$**: for $1 \le H$ and
$v \in \mathfrak{P}_{H,K}$,
$\sum_{k=1}^K \mathcal{D}_{H-1,K-1}(v^{\setminus k}) = \mathcal{D}_{H-1,K}(v)$. -/
theorem sum_denomVal_deleteAt_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    ∑ k : Fin K, denomVal (H - 1) (K - 1) (deleteAt v k) = denomVal (H - 1) K v :=
  sum_denomVal_deleteAt_eq_of_denomVal_eq_zero hH
    (denomVal_eq_zero_of_mem_bellmanParetoFrontier hH hv)

/-- **Strict positivity of $\mathcal{D}_{H-1,K-1}(v^{\setminus k})$ on $\mathfrak{P}_{H,K}$**. -/
theorem denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    0 < denomVal (H - 1) (K - 1) (deleteAt v k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hH
  rcases hv with ⟨Ψ, hΨ⟩; cases Ψ with
  | cons r hr next =>
    cases n with
    | zero => exact (bp_step1_zero hr hΨ).1 k
    | succ m => rw [Nat.add_sub_cancel]; exact (bp_step1_succ (bp_joint_induction m) hr hΨ).1 k

/-- **Strict positivity of $\mathcal{D}_{H-1,K}(v)$ on $\mathfrak{P}_{H,K}$** ($1 \le H, K$). -/
theorem denomVal_sub_one_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    0 < denomVal (H - 1) K v := by
  rw [← sum_denomVal_deleteAt_of_mem_bellmanParetoFrontier hH hv]
  exact sum_pos (fun k _ ↦ denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier hH hv k)
    ⟨⟨0, by omega⟩, mem_univ _⟩

/-- **Strict positivity of `optimalOdds H v k` on $\mathfrak{P}_{H,K}$**. -/
theorem optimalOdds_pos_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) (k : Fin K) :
    0 < optimalOdds H v k :=
  div_pos (denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier hH hv k)
    (denomVal_sub_one_pos_of_mem_bellmanParetoFrontier hH (Fin.pos k) hv)

/-- **Unit-sum property of `optimalOdds H v` on $\mathfrak{P}_{H,K}$**. -/
theorem sum_optimalOdds_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    ∑ k : Fin K, optimalOdds H v k = 1 := by
  simp_rw [optimalOdds_apply, div_eq_mul_inv]
  rw [← sum_mul, sum_denomVal_deleteAt_of_mem_bellmanParetoFrontier hH hv]
  exact mul_inv_cancel₀ (denomVal_sub_one_pos_of_mem_bellmanParetoFrontier hH hK hv).ne'

/-- **Validity of the optimal odds vector on $\mathfrak{P}_{H,K}$**: for $1 \le H$, $1 \le K$, and
$v \in \mathfrak{P}_{H,K}$, `optimalOdds H v ∈ openSimplex K`. -/
theorem optimalOdds_mem_openSimplex_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    (hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    optimalOdds H v ∈ openSimplex K :=
  mem_openSimplex_iff.mpr ⟨optimalOdds_pos_of_mem_bellmanParetoFrontier hH hv,
    sum_optimalOdds_of_mem_bellmanParetoFrontier hH hK hv⟩

/-- For $1 \le H$ and $v \in \mathfrak{P}_{H+1,K}$, stepping $v$ by `optimalOdds (H + 1) v` on any
outcome $k \in [K]$ lands in $\mathfrak{P}_{H,K}$. -/
theorem stepResidualVec_optimalOdds_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier (H + 1) K) (k : Fin K) :
    stepResidualVec v (optimalOdds (H + 1) v) k ∈ bellmanParetoFrontier H K := by
  rcases hv with ⟨Ψ, hΨ⟩; cases Ψ with
  | cons r hr next =>
    rw [← funext (firstAction_eq_optimalOdds_of_achievesResidualVec hr hΨ)]
    exact ⟨next (basisVec K k), (achievesResidualVec_cons_iff hH hr).mp hΨ k⟩

/-- When $\mathcal{D}_{H,K}(v) = 0$ ($1 \le H$), `normalizedOdds H v = optimalOdds H v`. -/
theorem normalizedOdds_eq_optimalOdds {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    (hv : denomVal H K v = 0) :
    normalizedOdds H v = optimalOdds H v := by
  ext k; rw [normalizedOdds_apply, optimalOdds_apply,
    sum_denomVal_deleteAt_eq_of_denomVal_eq_zero hH hv]

/-- If $1 \le K$ and $\mathcal{D}_{H-1,K-1}(v^{\setminus k}) > 0$ for all $k \in [K]$, then
`normalizedOdds H v ∈ openSimplex K`. -/
theorem normalizedOdds_mem_openSimplex {H K : ℕ} (hK : 1 ≤ K) {v : Fin K → ℝ}
    (hpos : ∀ k : Fin K, 0 < denomVal (H - 1) (K - 1) (deleteAt v k)) :
    normalizedOdds H v ∈ openSimplex K := by
  have hsum_pos : 0 < ∑ j : Fin K, denomVal (H - 1) (K - 1) (deleteAt v j) :=
    sum_pos (fun j _ ↦ hpos j) ⟨⟨0, by omega⟩, mem_univ _⟩
  refine mem_openSimplex_iff.mpr ⟨fun k ↦ div_pos (hpos k) hsum_pos, ?_⟩
  simp_rw [normalizedOdds_apply, div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ hsum_pos.ne'

/-- **Exact step-invariance of $\mathcal{D}$ under `normalizedOdds`**: for $1 \le H$ and
$k \in [K]$, if $\mathcal{D}_{H-1,K-1}(v^{\setminus k}) \neq 0$, then
$\mathcal{D}_{H-1,K}({}^k v) = \mathcal{D}_{H,K}(v)$. -/
theorem denomVal_sub_one_stepResidualVec_normalizedOdds {H K : ℕ} (hH : 1 ≤ H) {v : Fin K → ℝ}
    {k : Fin K} (hk : denomVal (H - 1) (K - 1) (deleteAt v k) ≠ 0) :
    denomVal (H - 1) K (stepResidualVec v (normalizedOdds H v) k) = denomVal H K v := by
  have hupd := denomVal_update_sub (H - 1) v k (v k - 1 / normalizedOdds H v k)
  rw [← stepResidualVec_eq_update] at hupd
  have hdiv : 1 / normalizedOdds H v k * denomVal (H - 1) (K - 1) (deleteAt v k) =
      ∑ j : Fin K, denomVal (H - 1) (K - 1) (deleteAt v j) := by
    rw [normalizedOdds_apply, one_div_div, div_mul_cancel₀ _ hk]
  linarith [sum_denomVal_deleteAt_eq_sub hH v]

end Papers.arxiv_2506_16253
