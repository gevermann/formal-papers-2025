module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2512_04510.NewtonSystem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBBV Quantum Query Lower Bound Refuting Lemma 3, Bullet 2 (`arXiv:2512.04510`, `lem: block1`)

Proves an unconditional `Ω(√n)` quantum query lower bound under standard Lean axioms showing
that Lemma 3, bullet 2 (`lem: block1`, `main.tex:681-689`) — which claims that given `A` and
`S` stored on QRAM (without classically computing `r = σ - M z`), one can prepare the residual
state `|r⟩` using `O(polylog(n / ε))` queries to QRAM — is irreparably false.

## Main definitions

- `AddressControlledOracle`: coherent address-local QRAM query unitary on `Addr × Work`
  (strictly subsuming `Cslib.Quantum.xorQuery` and KP-tree controlled rotations).
- `QRAMQueryAlgo`: arbitrary `T`-query quantum algorithm with arbitrary workspace and arbitrary
  input-independent unitaries between QRAM queries.
- `KPTreeAddr`, `kpTreeTable`: full Kerenidis–Prakash QRAM memory table storing every entry
  `A_{ij}` together with all subset partial squared row norms and partial squared Frobenius
  norms.
- `hardLP`: explicit `2 × (8 K + 2)` fully dense `±1` integer LP family satisfying every
  standing and local hypothesis of `arXiv:2512.04510` (integer data, full row rank, strict
  primal and dual feasibility, nonempty `𝒫𝒟*`, `δ((y⁰, s⁰), 1) < 1/2`, identical KP-tree
  internal nodes, and identical `A e = b`).

## Main results

- `bbbv_hybrid_sum_sq_le`: Bennett–Bernstein–Brassard–Vazirani (1997) hybrid bound over
  pairwise-disjoint modified address sets: `∑_j ‖ψ_T(T_j) - ψ_T(T₀)‖² ≤ 4 T²`.
- `lemma_block1_bullet2_lower_bound`: any `T`-query QRAM algorithm preparing `|r⟩` within
  error `ε ∈ [0, 1/2)` on all valid LP instances of size `(2, 8K + 2)` requires
  `T ≥ ((1 - 2ε) / 4) √K`.
- `lemma_block1_bullet2_refuted_no_polylog`: no constants `C > 0`, `d : ℕ` can bound the QRAM
  query count by `C (log(n / ε))^d` across all valid standing-hypothesis LP instances.
- `hardLP_standing_hyps_nonvacuity`: unconditional non-degenerate witness (`K = 1`, `m = 2`,
  `n = 10`) inhabiting all standing and local hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset StandardLP

/-! ### Part 1: Coherent Address-Controlled QRAM Query Model & BBBV Hybrid Bound -/

/-- A coherent address-controlled QRAM query oracle on address register `Addr` and arbitrary
data/workspace register `Work`: for each memory table `tab : Addr → Val`, `query tab` is a
unitary matrix block-diagonal in `Addr` whose block on address `a` depends only on `tab a`. -/
structure AddressControlledOracle (Addr Val Work : Type*)
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] where
  /-- Coherent query unitary for memory table `tab`. -/
  query : (Addr → Val) → Matrix.unitaryGroup (Addr × Work) ℂ
  /-- The query unitary does not change the address register. -/
  block_diag : ∀ tab a₁ w₁ a₂ w₂, a₁ ≠ a₂ → (query tab).1 (a₁, w₁) (a₂, w₂) = 0
  /-- On any address `a` where two tables store the same value, the query blocks coincide. -/
  local_val : ∀ tab₁ tab₂ a w₁ w₂,
    tab₁ a = tab₂ a → (query tab₁).1 (a, w₁) (a, w₂) = (query tab₂).1 (a, w₁) (a, w₂)

/-- Connection to `CslibFrontier`: `Cslib.Quantum.xorQuery` on embedded `(a, b)` registers of an
`m`-qubit system is an address-controlled QRAM oracle on address register `Fin a → Bool` and
workspace `(Fin b → Bool) × ({ j // ¬∃ i, Aemb i = j } → Bool)`. -/
noncomputable def xorQueryOracle {a b m : ℕ} (Aemb : Fin (a + b) ↪ Fin m) :
    AddressControlledOracle (Fin a → Bool) (Fin b → Bool)
      ((Fin b → Bool) × ({ j // ¬∃ i, Aemb i = j } → Bool)) := by
  let e : (Fin a → Bool) × ((Fin b → Bool) × ({ j // ¬∃ i, Aemb i = j } → Bool)) ≃
      (Fin m → Bool) := (Cslib.Quantum.queryRegisters Aemb).symm
  refine
    { query := fun tab ↦
        ⟨Matrix.of fun p q ↦ (Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e p) (e q), ?_⟩
      block_diag := ?_
      local_val := ?_ }
  · rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hsum :
        ∑ r : (Fin a → Bool) × ((Fin b → Bool) × ({ j // ¬∃ i, Aemb i = j } → Bool)),
          (Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e p) (e r) *
            star ((Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e q) (e r)) =
        ∑ x : Fin m → Bool,
          (Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e p) x *
            star ((Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e q) x) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum]
    have hu := Matrix.mem_unitaryGroup_iff.mp (Cslib.Quantum.xorQuery tab Aemb).matrix.2
    have hpq := congrFun (congrFun hu (e p)) (e q)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, e.injective.eq_iff] using hpq
  · intro tab a₁ w₁ a₂ w₂ hne
    have hket := Cslib.Quantum.xorQuery_eval_ket tab Aemb a₂ w₂.1 w₂.2
    have hmat : (Cslib.Quantum.xorQuery tab Aemb).matrix.1 (e (a₁, w₁)) (e (a₂, w₂)) =
        ((Cslib.Quantum.xorQuery tab Aemb).eval (Cslib.Quantum.ket (e (a₂, w₂)))).ofLp
          (e (a₁, w₁)) := by
      rw [Cslib.Quantum.PlacedGate.eval_ket_apply]
    have he2 : e (a₂, w₂) = (Cslib.Quantum.queryRegisters Aemb).symm (a₂, w₂.1, w₂.2) := rfl
    dsimp only
    rw [Matrix.of_apply, hmat, he2, hket]
    have hne_e : e (a₁, w₁) ≠
        (Cslib.Quantum.queryRegisters Aemb).symm (a₂, w₂.1 + tab a₂, w₂.2) := by
      intro heq
      have happ := congrArg (fun x ↦ (Cslib.Quantum.queryRegisters Aemb x).1) heq
      simp only [e, Equiv.apply_symm_apply] at happ
      exact hne happ
    simp [Cslib.Quantum.ket, EuclideanSpace.single, hne_e]
  · intro tab₁ tab₂ addr w₁ w₂ hval
    have hket1 := Cslib.Quantum.xorQuery_eval_ket tab₁ Aemb addr w₂.1 w₂.2
    have hket2 := Cslib.Quantum.xorQuery_eval_ket tab₂ Aemb addr w₂.1 w₂.2
    have hmat1 : (Cslib.Quantum.xorQuery tab₁ Aemb).matrix.1 (e (addr, w₁)) (e (addr, w₂)) =
        ((Cslib.Quantum.xorQuery tab₁ Aemb).eval (Cslib.Quantum.ket (e (addr, w₂)))).ofLp
          (e (addr, w₁)) := by
      rw [Cslib.Quantum.PlacedGate.eval_ket_apply]
    have hmat2 : (Cslib.Quantum.xorQuery tab₂ Aemb).matrix.1 (e (addr, w₁)) (e (addr, w₂)) =
        ((Cslib.Quantum.xorQuery tab₂ Aemb).eval (Cslib.Quantum.ket (e (addr, w₂)))).ofLp
          (e (addr, w₁)) := by
      rw [Cslib.Quantum.PlacedGate.eval_ket_apply]
    have he2 : e (addr, w₂) = (Cslib.Quantum.queryRegisters Aemb).symm (addr, w₂.1, w₂.2) := rfl
    dsimp only
    rw [Matrix.of_apply, Matrix.of_apply, hmat1, hmat2, he2, hket1, hket2, hval]

/-- A `T`-query quantum algorithm interacting with an address-controlled QRAM oracle. -/
structure QRAMQueryAlgo (Addr Val Work : Type*)
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] (T : ℕ) where
  /-- Coherent QRAM query oracle. -/
  oracle : AddressControlledOracle Addr Val Work
  /-- Initial quantum state (unit vector). -/
  init : EuclideanSpace ℂ (Addr × Work)
  /-- Unit norm of `init`. -/
  norm_init : ‖init‖ = 1
  /-- Input-independent unitaries `U_0, U_1, …, U_T` applied before/between/after queries. -/
  step : Fin (T + 1) → Matrix.unitaryGroup (Addr × Work) ℂ

/-- Unitary matrix action on `EuclideanSpace ℂ ι`. -/
private noncomputable def applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (U.1 *ᵥ ψ.ofLp)

private theorem norm_applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ := by
  have heq : applyUnitary U ψ = Cslib.Quantum.unitaryEquiv U ψ := by
    ext i
    simp [applyUnitary, Cslib.Quantum.unitaryEquiv_apply]
  rw [heq]
  exact (Cslib.Quantum.unitaryEquiv U).norm_map ψ

private theorem applyUnitary_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ ι) :
    applyUnitary U (ψ₁ - ψ₂) = applyUnitary U ψ₁ - applyUnitary U ψ₂ := by
  ext i
  simp [applyUnitary, Matrix.mulVec_sub]

/-- State of `alg` after `t ≤ T` oracle queries on memory table `tab`. -/
noncomputable def QRAMQueryAlgo.stateAt {Addr Val Work : Type*}
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] {T : ℕ}
    (alg : QRAMQueryAlgo Addr Val Work T) (tab : Addr → Val) :
    (t : ℕ) → t ≤ T → EuclideanSpace ℂ (Addr × Work)
  | 0, _ => applyUnitary (alg.step 0) alg.init
  | t + 1, ht =>
      applyUnitary (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩)
        (applyUnitary (alg.oracle.query tab) (alg.stateAt tab t (Nat.le_of_succ_le ht)))

/-- Final output state of `alg` after all `T` QRAM queries on memory table `tab`. -/
noncomputable def QRAMQueryAlgo.evalState {Addr Val Work : Type*}
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] {T : ℕ}
    (alg : QRAMQueryAlgo Addr Val Work T) (tab : Addr → Val) :
    EuclideanSpace ℂ (Addr × Work) :=
  alg.stateAt tab T le_rfl

/-- Every intermediate state of `alg` is a unit vector. -/
theorem QRAMQueryAlgo.norm_stateAt {Addr Val Work : Type*}
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] {T : ℕ}
    (alg : QRAMQueryAlgo Addr Val Work T) (tab : Addr → Val) :
    ∀ (t : ℕ) (ht : t ≤ T), ‖alg.stateAt tab t ht‖ = 1
  | 0, _ => by simp [QRAMQueryAlgo.stateAt, norm_applyUnitary, alg.norm_init]
  | t + 1, ht => by
      simp [QRAMQueryAlgo.stateAt, norm_applyUnitary, alg.norm_stateAt tab t (Nat.le_of_succ_le ht)]

/-- Single-query disturbance bound for an address-controlled oracle: if `tab'` and `tab₀` agree
outside `S`, then `‖Q(tab') ψ - Q(tab₀) ψ‖ ≤ 2 √(∑_{a ∈ S} ∑_w ‖ψ(a, w)‖²)`. -/
private theorem oracle_diff_norm_le {Addr Val Work : Type*}
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work]
    (orc : AddressControlledOracle Addr Val Work) (tab' tab₀ : Addr → Val)
    (ψ : EuclideanSpace ℂ (Addr × Work)) (S : Finset Addr)
    (hS : ∀ a, a ∉ S → tab' a = tab₀ a) :
    ‖applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ‖ ≤
      2 * √(∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2) := by
  -- For any `a`, let `ψ_a` be the restriction of `ψ` to address `a` (zero outside `a`).
  let restrict (a : Addr) : EuclideanSpace ℂ (Addr × Work) :=
    WithLp.toLp 2 fun p ↦ if p.1 = a then ψ.ofLp p else 0
  -- Since `orc.query` is block-diagonal in `Addr`, `(Q tab ψ)(a, w) = (Q tab (restrict a))(a, w)`.
  have hblock (tab : Addr → Val) (a : Addr) (w : Work) :
      (applyUnitary (orc.query tab) ψ).ofLp (a, w) =
        (applyUnitary (orc.query tab) (restrict a)).ofLp (a, w) := by
    simp only [applyUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, restrict]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    by_cases ha : a' = a
    · subst ha; simp
    · simp [ha, orc.block_diag tab a w a' w' (Ne.symm ha)]
  -- Outside `a`, `Q tab (restrict a)` vanishes.
  have hzero_off (tab : Addr → Val) (a a' : Addr) (w' : Work) (hne : a' ≠ a) :
      (applyUnitary (orc.query tab) (restrict a)).ofLp (a', w') = 0 := by
    simp only [applyUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, restrict]
    refine Finset.sum_eq_zero fun a'' _ ↦ Finset.sum_eq_zero fun w'' _ ↦ ?_
    by_cases ha : a'' = a
    · subst ha; simp [orc.block_diag tab a' w' a'' w'' hne]
    · simp [ha]
  -- On any address `a ∉ S` (so `tab' a = tab₀ a`), the two outputs agree at `(a, w)`.
  have hagree (a : Addr) (ha : a ∉ S) (w : Work) :
      (applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ).ofLp (a, w) = 0 := by
    have heq : tab' a = tab₀ a := hS a ha
    simp only [WithLp.ofLp_sub, Pi.sub_apply, applyUnitary, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, sub_eq_zero]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
    by_cases h1 : a = a'
    · subst h1; rw [orc.local_val tab' tab₀ a w w' heq]
    · rw [orc.block_diag tab' a w a' w' h1, orc.block_diag tab₀ a w a' w' h1]
  -- On any address `a ∈ S`, the slice squared norm is `≤ 4 * ∑_w ‖ψ(a, w)‖²`.
  have hslice (a : Addr) :
      ∑ w : Work,
          ‖(applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ).ofLp (a, w)‖ ^ 2 ≤
        4 * ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2 := by
    have hnorm_rest : ‖restrict a‖ ^ 2 = ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun w _ ↦ by simp [restrict]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun w _ ↦ by simp [restrict, ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    have hdiff_eq :
        ∑ w : Work,
            ‖(applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ).ofLp (a, w)‖ ^ 2 =
          ‖applyUnitary (orc.query tab') (restrict a) -
            applyUnitary (orc.query tab₀) (restrict a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun w _ ↦ by
          simp only [WithLp.ofLp_sub, Pi.sub_apply, hblock tab' a w, hblock tab₀ a w]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun w' _ ↦ by
          simp [hzero_off tab' a a' w' ha', hzero_off tab₀ a a' w' ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdiff_eq, ← hnorm_rest]
    have htri : ‖applyUnitary (orc.query tab') (restrict a) -
        applyUnitary (orc.query tab₀) (restrict a)‖ ≤ 2 * ‖restrict a‖ := by
      calc ‖applyUnitary (orc.query tab') (restrict a) -
              applyUnitary (orc.query tab₀) (restrict a)‖
          ≤ ‖applyUnitary (orc.query tab') (restrict a)‖ +
              ‖applyUnitary (orc.query tab₀) (restrict a)‖ := norm_sub_le _ _
        _ = ‖restrict a‖ + ‖restrict a‖ := by rw [norm_applyUnitary, norm_applyUnitary]
        _ = 2 * ‖restrict a‖ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [show (2 * ‖restrict a‖) ^ 2 = 4 * ‖restrict a‖ ^ 2 by ring]
  have htotal_sq :
      ‖applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ‖ ^ 2 ≤
        4 * ∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
    have hfilt :
        ∑ a : Addr, ∑ w : Work,
            ‖(applyUnitary (orc.query tab') ψ -
              applyUnitary (orc.query tab₀) ψ).ofLp (a, w)‖ ^ 2 =
        ∑ a ∈ S, ∑ w : Work,
            ‖(applyUnitary (orc.query tab') ψ -
              applyUnitary (orc.query tab₀) ψ).ofLp (a, w)‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ ?_
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have h0 := hagree a ha w
      simp [h0]
    rw [hfilt]
    exact Finset.sum_le_sum fun a _ ↦ hslice a
  have hsum_nn : 0 ≤ ∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_sq : (2 * √(∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2)) ^ 2 =
      4 * ∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn]; ring
  nlinarith [norm_nonneg (applyUnitary (orc.query tab') ψ - applyUnitary (orc.query tab₀) ψ),
    Real.sqrt_nonneg (∑ a ∈ S, ∑ w : Work, ‖ψ.ofLp (a, w)‖ ^ 2)]

/-- **BBBV (1997) hybrid bound for coherent QRAM queries**:
for any `T`-query algorithm `alg`, base table `tab₀`, and `K` modified tables `tab : Fin K → _`
whose modified address sets `{a | tab j a ≠ tab₀ a}` are pairwise disjoint:
`∑ j : Fin K, ‖alg.evalState (tab j) - alg.evalState tab₀‖² ≤ 4 * T²`. -/
theorem bbbv_hybrid_sum_sq_le {Addr Val Work : Type*}
    [Fintype Addr] [DecidableEq Addr] [Fintype Work] [DecidableEq Work] {T K : ℕ}
    (alg : QRAMQueryAlgo Addr Val Work T) (tab₀ : Addr → Val) (tab : Fin K → Addr → Val)
    (hdisj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ a : Addr, tab j₁ a = tab₀ a ∨ tab j₂ a = tab₀ a) :
    ∑ j : Fin K, ‖alg.evalState (tab j) - alg.evalState tab₀‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by
  classical
  let modSet (tab' : Addr → Val) : Finset Addr := Finset.univ.filter fun a ↦ tab' a ≠ tab₀ a
  have hmodSet (tab' : Addr → Val) (a : Addr) (ha : a ∉ modSet tab') : tab' a = tab₀ a := by
    by_contra hne
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
  -- Step 1: telescoping bound for each `tab'` at query count `t ≤ T`.
  have htele (tab' : Addr → Val) : ∀ (t : ℕ) (ht : t ≤ T),
      ‖alg.stateAt tab' t ht - alg.stateAt tab₀ t ht‖ ≤
        ∑ s : Fin t,
          2 * √(∑ a ∈ modSet tab',
            ∑ w : Work,
              ‖(alg.stateAt tab₀ s.1 (Nat.le_trans (Nat.le_of_lt s.2) ht)).ofLp (a, w)‖ ^ 2) := by
    intro t ht
    induction t with
    | zero =>
      simp [QRAMQueryAlgo.stateAt]
    | succ t ih =>
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have hdecomp : alg.stateAt tab' (t + 1) ht - alg.stateAt tab₀ (t + 1) ht =
          applyUnitary (alg.step ⟨t + 1, Nat.succ_lt_succ ht⟩)
            (applyUnitary (alg.oracle.query tab')
                (alg.stateAt tab' t ht' - alg.stateAt tab₀ t ht') +
              (applyUnitary (alg.oracle.query tab') (alg.stateAt tab₀ t ht') -
                applyUnitary (alg.oracle.query tab₀) (alg.stateAt tab₀ t ht'))) := by
        simp only [QRAMQueryAlgo.stateAt, applyUnitary_sub]
        ext p
        simp only [applyUnitary, Matrix.mulVec_add, Matrix.mulVec_sub, WithLp.ofLp_add,
          WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
        ring
      have hstep_norm :
          ‖alg.stateAt tab' (t + 1) ht - alg.stateAt tab₀ (t + 1) ht‖ ≤
            ‖alg.stateAt tab' t ht' - alg.stateAt tab₀ t ht'‖ +
              ‖applyUnitary (alg.oracle.query tab') (alg.stateAt tab₀ t ht') -
                applyUnitary (alg.oracle.query tab₀) (alg.stateAt tab₀ t ht')‖ := by
        rw [hdecomp, norm_applyUnitary]
        calc ‖applyUnitary (alg.oracle.query tab')
                  (alg.stateAt tab' t ht' - alg.stateAt tab₀ t ht') +
                (applyUnitary (alg.oracle.query tab') (alg.stateAt tab₀ t ht') -
                  applyUnitary (alg.oracle.query tab₀) (alg.stateAt tab₀ t ht'))‖
            ≤ ‖applyUnitary (alg.oracle.query tab')
                  (alg.stateAt tab' t ht' - alg.stateAt tab₀ t ht')‖ +
                ‖applyUnitary (alg.oracle.query tab') (alg.stateAt tab₀ t ht') -
                  applyUnitary (alg.oracle.query tab₀) (alg.stateAt tab₀ t ht')‖ := norm_add_le _ _
          _ = _ := by rw [norm_applyUnitary]
      have hdist := oracle_diff_norm_le alg.oracle tab' tab₀ (alg.stateAt tab₀ t ht')
        (modSet tab') (hmodSet tab')
      have hsum_succ :
          ∑ s : Fin (t + 1),
              2 * √(∑ a ∈ modSet tab',
                ∑ w : Work,
                  ‖(alg.stateAt tab₀ s.1 (Nat.le_trans (Nat.le_of_lt s.2) ht)).ofLp (a, w)‖ ^ 2) =
          (∑ s : Fin t,
              2 * √(∑ a ∈ modSet tab',
                ∑ w : Work,
                  ‖(alg.stateAt tab₀ s.1 (Nat.le_trans (Nat.le_of_lt s.2) ht')).ofLp (a, w)‖ ^ 2)) +
            2 * √(∑ a ∈ modSet tab',
              ∑ w : Work, ‖(alg.stateAt tab₀ t ht').ofLp (a, w)‖ ^ 2) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      rw [hsum_succ]
      linarith [ih ht']
  -- Step 2: Cauchy–Schwarz on each `j : Fin K`, then sum over `j` using pairwise disjointness.
  let q (s : Fin T) (a : Addr) : ℝ :=
    ∑ w : Work, ‖(alg.stateAt tab₀ s.1 (Nat.le_of_lt s.2)).ofLp (a, w)‖ ^ 2
  have hq_nn (s : Fin T) (a : Addr) : 0 ≤ q s a :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq_sum_one (s : Fin T) : ∑ a : Addr, q s a = 1 := by
    have hnorm := alg.norm_stateAt tab₀ s.1 (Nat.le_of_lt s.2)
    have hsq : ‖alg.stateAt tab₀ s.1 (Nat.le_of_lt s.2)‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hsq
    exact hsq
  have hj_sq (j : Fin K) :
      ‖alg.evalState (tab j) - alg.evalState tab₀‖ ^ 2 ≤
        4 * (T : ℝ) * ∑ s : Fin T, ∑ a ∈ modSet (tab j), q s a := by
    have h1 := htele (tab j) T le_rfl
    have h2 : ‖alg.evalState (tab j) - alg.evalState tab₀‖ ^ 2 ≤
        (∑ s : Fin T, 2 * √(∑ a ∈ modSet (tab j), q s a)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin T)))
      (f := fun s : Fin T ↦ 2 * √(∑ a ∈ modSet (tab j), q s a))
    have hsq_term (s : Fin T) :
        (2 * √(∑ a ∈ modSet (tab j), q s a)) ^ 2 = 4 * ∑ a ∈ modSet (tab j), q s a := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ hq_nn s a)]; ring
    have hcard : ((Finset.univ : Finset (Fin T)).card : ℝ) = (T : ℝ) := by simp
    rw [hcard] at hcs
    calc ‖alg.evalState (tab j) - alg.evalState tab₀‖ ^ 2
        ≤ (T : ℝ) * ∑ s : Fin T, (2 * √(∑ a ∈ modSet (tab j), q s a)) ^ 2 := h2.trans hcs
      _ = (T : ℝ) * ∑ s : Fin T, 4 * ∑ a ∈ modSet (tab j), q s a := by
            congr 1; exact Finset.sum_congr rfl fun s _ ↦ hsq_term s
      _ = 4 * (T : ℝ) * ∑ s : Fin T, ∑ a ∈ modSet (tab j), q s a := by
            rw [← Finset.mul_sum]; ring
  have hdisj_sets (j₁ j₂ : Fin K) (hne : j₁ ≠ j₂) :
      Disjoint (modSet (tab j₁)) (modSet (tab j₂)) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 : tab j₁ a ≠ tab₀ a := (Finset.mem_filter.mp ha₁).2
    have h2 : tab j₂ a ≠ tab₀ a := (Finset.mem_filter.mp ha₂).2
    rcases hdisj j₁ j₂ hne a with h | h
    · exact h1 h
    · exact h2 h
  calc ∑ j : Fin K, ‖alg.evalState (tab j) - alg.evalState tab₀‖ ^ 2
      ≤ ∑ j : Fin K, 4 * (T : ℝ) * ∑ s : Fin T, ∑ a ∈ modSet (tab j), q s a :=
        Finset.sum_le_sum fun j _ ↦ hj_sq j
    _ = 4 * (T : ℝ) * ∑ s : Fin T, ∑ j : Fin K, ∑ a ∈ modSet (tab j), q s a := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * (T : ℝ) * ∑ s : Fin T, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
        have hbi : ∑ j : Fin K, ∑ a ∈ modSet (tab j), q s a =
            ∑ a ∈ Finset.univ.biUnion (fun j : Fin K ↦ modSet (tab j)), q s a := by
          symm
          exact Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hdisj_sets j₁ j₂ hne
        rw [hbi, ← hq_sum_one s]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ hq_nn s a
    _ = 4 * (T : ℝ) ^ 2 := by simp [sq]; ring

/-! ### Part 2: Full KP-Tree QRAM Table and Hard Integer LP Family -/

/-- Full KP-tree QRAM address space for an `m × n` matrix `A`:
- `Sum.inl (i, j)` addresses entry `A_{ij}`;
- `Sum.inr (Sum.inl (i, S))` addresses the partial squared row norm `∑_{j ∈ S} A_{ij}²` for any
  subset `S ⊆ Fin n` (strictly subsuming every binary-tree internal node);
- `Sum.inr (Sum.inr I)` addresses the partial squared Frobenius norm `∑_{i ∈ I} ‖A_{i,·}‖₂²`
  for any subset `I ⊆ Fin m`. -/
abbrev KPTreeAddr (m n : ℕ) : Type :=
  (Fin m × Fin n) ⊕ ((Fin m × Finset (Fin n)) ⊕ Finset (Fin m))

/-- Full KP-tree QRAM table associated with a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
def kpTreeTable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : KPTreeAddr m n → ℝ
  | Sum.inl (i, j) => A i j
  | Sum.inr (Sum.inl (i, S)) => ∑ j ∈ S, (A i j) ^ 2
  | Sum.inr (Sum.inr I) => ∑ i ∈ I, ∑ j : Fin n, (A i j) ^ 2

/-- Whenever two matrices satisfy `(A i j)² = (B i j)²` for all `i, j`, their KP-tree QRAM
tables agree identically on every internal node. -/
theorem kpTreeTable_internal_eq_of_sq_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hsq : ∀ i j, (A i j) ^ 2 = (B i j) ^ 2) (addr : (Fin m × Finset (Fin n)) ⊕ Finset (Fin m)) :
    kpTreeTable A (Sum.inr addr) = kpTreeTable B (Sum.inr addr) := by
  cases addr with
  | inl p =>
    simp only [kpTreeTable]
    exact Finset.sum_congr rfl fun j _ ↦ hsq p.1 j
  | inr I =>
    simp only [kpTreeTable]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsq i j

/-- Base `2 × (8K + 2)` dense `±1` integer matrix `A₀`:
- columns `0, 1` form `[[1, 1], [1, -1]]` (nonsingular, full row rank `2`);
- remaining `8K` columns repeat the orthogonal zero-sum 4-block
  `[[1, 1, -1, -1], [1, -1, 1, -1]]` `2K` times. -/
def hardBaseA (K : ℕ) : Matrix (Fin 2) (Fin (8 * K + 2)) ℤ :=
  Matrix.of fun i j ↦
    if j.1 = 0 then 1
    else if j.1 = 1 then (if i = 0 then 1 else -1)
    else
      let rem := (j.1 - 2) % 4
      if i = 0 then (if rem < 2 then 1 else -1)
      else (if rem = 0 ∨ rem = 2 then 1 else -1)

/-- First flipped column index in Block 1 (`s_j = 1`, where `hardBaseA K r col = -1`). -/
def flipCol1 (K : ℕ) (r : Fin 2) (u : Fin K) : Fin (8 * K + 2) :=
  if r = 0 then ⟨2 + 4 * u.1 + 2, by omega⟩
  else ⟨2 + 4 * u.1 + 1, by omega⟩

/-- Second flipped column index in Block 2 (`s_j = 2`, where `hardBaseA K r col = +1`). -/
def flipCol2 (K : ℕ) (u : Fin K) : Fin (8 * K + 2) :=
  ⟨2 + 4 * K + 4 * u.1, by omega⟩

/-- Perturbed `2 × (8K + 2)` dense `±1` integer matrix `A^{(r, u)}` obtained from `hardBaseA K`
by flipping ONLY the two entries `(r, flipCol1 K r u)` (`-1 ↦ +1`) and `(r, flipCol2 K u)`
(`+1 ↦ -1`). -/
def hardA (K : ℕ) (r : Fin 2) (u : Fin K) : Matrix (Fin 2) (Fin (8 * K + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i = r ∧ (j = flipCol1 K r u ∨ j = flipCol2 K u) then -(hardBaseA K i j)
    else hardBaseA K i j

/-- Fixed integer right-hand side `b = (2, 0)`. -/
def hardB : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 0

/-- Fixed integer cost / initial slack `c = s₀`: `1` on columns `< 4K + 2` and `2` on the last
`4K` columns. -/
def hardC (K : ℕ) : Fin (8 * K + 2) → ℤ :=
  fun j ↦ if j.1 < 4 * K + 2 then 1 else 2

/-- Hard integer LP instance `hardLP K r u` of size `(2, 8K + 2)`. -/
def hardLP (K : ℕ) (r : Fin 2) (u : Fin K) : IntLP 2 (8 * K + 2) where
  A := hardA K r u
  b := hardB
  c := hardC K

/-- Every entry of `hardBaseA K` is `±1` (hence squared value is `1` and matrix is 100% dense). -/
theorem hardBaseA_sq_one (K : ℕ) (i : Fin 2) (j : Fin (8 * K + 2)) :
    (hardBaseA K i j : ℝ) ^ 2 = 1 := by
  dsimp only [hardBaseA, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Every entry of `hardA K r u` is `±1` (squared value `1`, nonzero everywhere). -/
theorem hardA_sq_one (K : ℕ) (r : Fin 2) (u : Fin K) (i : Fin 2) (j : Fin (8 * K + 2)) :
    (hardA K r u i j : ℝ) ^ 2 = 1 := by
  dsimp only [hardA, Matrix.of_apply]
  split_ifs
  · rw [Int.cast_neg, neg_sq]; exact hardBaseA_sq_one K i j
  · exact hardBaseA_sq_one K i j

private theorem hardBaseA_of_ge_two (K : ℕ) (i : Fin 2) (j : Fin (8 * K + 2)) (hj : 2 ≤ j.1) :
    hardBaseA K i j =
      if i = 0 then (if (j.1 - 2) % 4 < 2 then 1 else -1)
      else (if (j.1 - 2) % 4 = 0 ∨ (j.1 - 2) % 4 = 2 then 1 else -1) := by
  dsimp only [hardBaseA, Matrix.of_apply]
  have h0 : j.1 ≠ 0 := by omega
  have h1 : j.1 ≠ 1 := by omega
  simp only [h0, h1, ↓reduceIte]

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Column index `2 + 4 * q + c` in block `q : Fin (2 * K)`, offset `c : Fin 4`. -/
private def blkIdx (K : ℕ) (q : Fin (2 * K)) (c : Fin 4) : Fin (8 * K + 2) :=
  ⟨2 + 4 * q.1 + c.1, by have := q.2; have := c.2; omega⟩

theorem hardBaseA_at_flipCol1 (K : ℕ) (r : Fin 2) (u : Fin K) :
    hardBaseA K r (flipCol1 K r u) = -1 := by
  rcases fin2_cases r with rfl | rfl
  · have h1 : (flipCol1 K 0 u).1 = 2 + 4 * u.1 + 2 := rfl
    rw [hardBaseA_of_ge_two K 0 (flipCol1 K 0 u) (by omega), h1]
    have hrem : (2 + 4 * u.1 + 2 - 2) % 4 = 2 := by omega
    rw [hrem]; decide
  · have h1 : (flipCol1 K 1 u).1 = 2 + 4 * u.1 + 1 := rfl
    rw [hardBaseA_of_ge_two K 1 (flipCol1 K 1 u) (by omega), h1]
    have hrem : (2 + 4 * u.1 + 1 - 2) % 4 = 1 := by omega
    rw [hrem]; decide

theorem hardBaseA_at_flipCol2 (K : ℕ) (r : Fin 2) (u : Fin K) :
    hardBaseA K r (flipCol2 K u) = 1 := by
  have h2 : (flipCol2 K u).1 = 2 + 4 * K + 4 * u.1 := rfl
  rw [hardBaseA_of_ge_two K r (flipCol2 K u) (by omega), h2]
  have hrem : (2 + 4 * K + 4 * u.1 - 2) % 4 = 0 := by omega
  rw [hrem]
  rcases fin2_cases r with rfl | rfl <;> decide

private theorem hardBaseA_blk_eval (K : ℕ) (i : Fin 2) (q : Fin (2 * K)) :
    hardBaseA K i (blkIdx K q 0) = 1 ∧
    hardBaseA K i (blkIdx K q 1) = (if i = 0 then 1 else -1) ∧
    hardBaseA K i (blkIdx K q 2) = (if i = 0 then -1 else 1) ∧
    hardBaseA K i (blkIdx K q 3) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hardBaseA_of_ge_two K i (blkIdx K q 0) (by dsimp [blkIdx]; omega)]
    have hrem : ((blkIdx K q 0).1 - 2) % 4 = 0 := by dsimp [blkIdx]; omega
    rw [hrem]; rcases fin2_cases i with rfl | rfl <;> decide
  · rw [hardBaseA_of_ge_two K i (blkIdx K q 1) (by dsimp [blkIdx]; omega)]
    have hrem : ((blkIdx K q 1).1 - 2) % 4 = 1 := by dsimp [blkIdx]; omega
    rw [hrem]; rcases fin2_cases i with rfl | rfl <;> decide
  · rw [hardBaseA_of_ge_two K i (blkIdx K q 2) (by dsimp [blkIdx]; omega)]
    have hrem : ((blkIdx K q 2).1 - 2) % 4 = 2 := by dsimp [blkIdx]; omega
    rw [hrem]; rcases fin2_cases i with rfl | rfl <;> decide
  · rw [hardBaseA_of_ge_two K i (blkIdx K q 3) (by dsimp [blkIdx]; omega)]
    have hrem : ((blkIdx K q 3).1 - 2) % 4 = 3 := by dsimp [blkIdx]; omega
    rw [hrem]; rcases fin2_cases i with rfl | rfl <;> decide

/-- Helper: sum over `Fin (8 * K + 2)` splits into `{0, 1}` plus `2 * K` blocks of `4`. -/
private theorem sum_fin_8K2 {K : ℕ} (f : Fin (8 * K + 2) → ℝ) :
    ∑ j : Fin (8 * K + 2), f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ q : Fin (2 * K),
          (f (blkIdx K q 0) + f (blkIdx K q 1) + f (blkIdx K q 2) + f (blkIdx K q 3)) := by
  have h01 : ∑ j : Fin (8 * K + 2), f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ t : Fin (8 * K), f ⟨t.1 + 2, by omega⟩ := by
    have h1 : ∑ j : Fin (8 * K + 2), f j = f 0 + ∑ j : Fin (8 * K + 1), f j.succ :=
      Fin.sum_univ_succ f
    have h2 : ∑ j : Fin (8 * K + 1), f j.succ =
        f (Fin.succ 0) + ∑ t : Fin (8 * K), f t.succ.succ :=
      Fin.sum_univ_succ (fun j : Fin (8 * K + 1) ↦ f j.succ)
    rw [h1, h2, ← add_assoc (f 0) (f (Fin.succ 0))]
    rfl
  rw [h01]
  congr 1
  let e : Fin (2 * K) × Fin 4 ≃ Fin (8 * K) :=
    { toFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
      invFun := fun t ↦ (⟨t.1 / 4, by have := t.2; omega⟩, ⟨t.1 % 4, by omega⟩)
      left_inv := fun p ↦ by ext <;> dsimp <;> omega
      right_inv := fun t ↦ by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f ⟨(e p).1 + 2, by omega⟩) (fun t ↦ f ⟨t.1 + 2, by omega⟩)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fin.sum_univ_four]
  have he (c : Fin 4) : (⟨(e (q, c)).1 + 2, by omega⟩ : Fin (8 * K + 2)) = blkIdx K q c := by
    ext; dsimp [e, blkIdx]; omega
  rw [he 0, he 1, he 2, he 3]

/-- On `hardBaseA K`, `A₀ *ᵥ (fun _ ↦ 1) = (2, 0)` (every 4-block sums to `0`). -/
private theorem hardBaseA_mulVec_ones (K : ℕ) :
    (hardBaseA K).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ ↦ 1) = fun i ↦ (hardB i : ℝ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one]
  rw [sum_fin_8K2]
  have hblk (q : Fin (2 * K)) :
      (hardBaseA K i (blkIdx K q 0) : ℝ) + (hardBaseA K i (blkIdx K q 1) : ℝ) +
        (hardBaseA K i (blkIdx K q 2) : ℝ) + (hardBaseA K i (blkIdx K q 3) : ℝ) = 0 := by
    rcases hardBaseA_blk_eval K i q with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    rcases fin2_cases i with rfl | rfl <;> norm_num
  have hsum0 : ∑ q : Fin (2 * K),
      ((hardBaseA K i (blkIdx K q 0) : ℝ) + (hardBaseA K i (blkIdx K q 1) : ℝ) +
        (hardBaseA K i (blkIdx K q 2) : ℝ) + (hardBaseA K i (blkIdx K q 3) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ hblk q
  rw [hsum0, add_zero]
  rcases fin2_cases i with rfl | rfl
  · simp [hardBaseA, hardB, Matrix.of_apply]; norm_num
  · simp [hardBaseA, hardB, Matrix.of_apply]

private theorem hardC_blkIdx (K : ℕ) (q : Fin (2 * K)) (c : Fin 4) :
    hardC K (blkIdx K q c) = if q.1 < K then 1 else 2 := by
  dsimp only [hardC, blkIdx]
  by_cases hq : q.1 < K
  · simp [hq, show 2 + 4 * q.1 + c.1 < 4 * K + 2 by have := c.2; omega]
  · simp [hq, show ¬ (2 + 4 * q.1 + c.1 < 4 * K + 2) by have := c.2; omega]

/-- On `hardBaseA K`, `A₀ *ᵥ (fun j ↦ (hardC K j)⁻¹) = (2, 0)` (each 4-block has constant
`hardC K` weight!). -/
private theorem hardBaseA_mulVec_invC (K : ℕ) :
    (hardBaseA K).map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ ((hardC K j : ℝ))⁻¹) =
      fun i ↦ (hardB i : ℝ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [sum_fin_8K2]
  have hblk (q : Fin (2 * K)) :
      (hardBaseA K i (blkIdx K q 0) : ℝ) * ((hardC K (blkIdx K q 0) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 1) : ℝ) * ((hardC K (blkIdx K q 1) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 2) : ℝ) * ((hardC K (blkIdx K q 2) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 3) : ℝ) * ((hardC K (blkIdx K q 3) : ℝ))⁻¹ = 0 := by
    rcases hardBaseA_blk_eval K i q with ⟨h0, h1, h2, h3⟩
    rw [hardC_blkIdx, hardC_blkIdx, hardC_blkIdx, hardC_blkIdx, h0, h1, h2, h3]
    rcases fin2_cases i with rfl | rfl <;> simp
  have hsum0 : ∑ q : Fin (2 * K),
      ((hardBaseA K i (blkIdx K q 0) : ℝ) * ((hardC K (blkIdx K q 0) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 1) : ℝ) * ((hardC K (blkIdx K q 1) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 2) : ℝ) * ((hardC K (blkIdx K q 2) : ℝ))⁻¹ +
        (hardBaseA K i (blkIdx K q 3) : ℝ) * ((hardC K (blkIdx K q 3) : ℝ))⁻¹) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ hblk q
  rw [hsum0, add_zero]
  rcases fin2_cases i with rfl | rfl
  · simp [hardBaseA, hardB, hardC, Matrix.of_apply]; norm_num
  · simp [hardBaseA, hardB, hardC, Matrix.of_apply]

/-- Difference formula between `(hardA K r u) *ᵥ w` and `(hardBaseA K) *ᵥ w`: only row `r`
changes, by `2 * w (flipCol1 K r u) - 2 * w (flipCol2 K u)`. -/
private theorem hardA_mulVec_sub_base (K : ℕ) (r : Fin 2) (u : Fin K) (w : Fin (8 * K + 2) → ℝ)
    (i : Fin 2) :
    ((hardA K r u).map (Int.cast : ℤ → ℝ) *ᵥ w) i -
        ((hardBaseA K).map (Int.cast : ℤ → ℝ) *ᵥ w) i =
      if i = r then 2 * w (flipCol1 K r u) - 2 * w (flipCol2 K u) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib]
  by_cases hir : i = r
  · subst hir
    have hne12 : flipCol1 K i u ≠ flipCol2 K u := by
      intro heq
      have hv := congrArg Fin.val heq
      fin_cases i <;> simp [flipCol1, flipCol2] at hv <;> omega
    have hterm (j : Fin (8 * K + 2)) :
        (hardA K i u i j : ℝ) * w j - (hardBaseA K i j : ℝ) * w j =
          if j = flipCol1 K i u then 2 * w j
          else if j = flipCol2 K u then -2 * w j
          else 0 := by
      by_cases h1 : j = flipCol1 K i u
      · subst h1
        have hb := hardBaseA_at_flipCol1 K i u
        simp [hardA, Matrix.of_apply, hb]; ring
      · by_cases h2 : j = flipCol2 K u
        · subst h2
          have hb := hardBaseA_at_flipCol2 K i u
          simp [hardA, Matrix.of_apply, h1, hb]; ring
        · simp [hardA, Matrix.of_apply, h1, h2]
    have hsum : ∑ j : Fin (8 * K + 2),
        ((hardA K i u i j : ℝ) * w j - (hardBaseA K i j : ℝ) * w j) =
        ∑ j : Fin (8 * K + 2),
          (if j = flipCol1 K i u then 2 * w j else 0) +
        ∑ j : Fin (8 * K + 2),
          (if j = flipCol2 K u then -2 * w j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm j]
      by_cases h1 : j = flipCol1 K i u
      · subst h1; simp [hne12]
      · by_cases h2 : j = flipCol2 K u
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hsum, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [hir, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hardA, Matrix.of_apply, hir]

/-- `hardLP K r u` has full row rank `2` (columns `0, 1` are `[[1, 1], [1, -1]]`). -/
theorem hardLP_fullRowRank (K : ℕ) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.HasFullRowRank := by
  rw [StandardLP.hasFullRowRank_iff]
  intro v₁ v₂ h12
  have hcol0 : ∀ i : Fin 2, hardA K r u i ⟨0, by omega⟩ = 1 := fun i ↦ by
    have hne1 : (⟨0, by omega⟩ : Fin (8 * K + 2)) ≠ flipCol1 K r u := by
      intro h; have hv := congrArg Fin.val h; fin_cases r <;> simp [flipCol1] at hv
    have hne2 : (⟨0, by omega⟩ : Fin (8 * K + 2)) ≠ flipCol2 K u := by
      intro h; have hv := congrArg Fin.val h; simp [flipCol2] at hv; omega
    dsimp only [hardA, Matrix.of_apply]
    simp only [hne1, hne2, or_self, and_false, ↓reduceIte]
    simp [hardBaseA, Matrix.of_apply]
  have hcol1 : ∀ i : Fin 2, hardA K r u i ⟨1, by omega⟩ = if i = 0 then 1 else -1 := fun i ↦ by
    have hne1 : (⟨1, by omega⟩ : Fin (8 * K + 2)) ≠ flipCol1 K r u := by
      intro h; have hv := congrArg Fin.val h; fin_cases r <;> simp [flipCol1] at hv
    have hne2 : (⟨1, by omega⟩ : Fin (8 * K + 2)) ≠ flipCol2 K u := by
      intro h; have hv := congrArg Fin.val h; simp [flipCol2] at hv; omega
    dsimp only [hardA, Matrix.of_apply]
    simp only [hne1, hne2, or_self, and_false, ↓reduceIte]
    simp [hardBaseA, Matrix.of_apply]
  have heq0 := congrFun h12 ⟨0, by omega⟩
  have heq1 := congrFun h12 ⟨1, by omega⟩
  simp only [hardLP, IntLP.toStandardLP_A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.map_apply, Fin.sum_univ_two, hcol0, hcol1] at heq0 heq1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at heq0 heq1
  funext i
  fin_cases i
  · change v₁ 0 = v₂ 0; linarith
  · change v₁ 1 = v₂ 1; linarith

/-- Every `hardLP K r u` is strictly primal feasible with `x₀ = (1, …, 1) > 0`
(in particular `A e = b` is completely invariant across all instances!). -/
theorem hardLP_strictlyPrimalFeasible (K : ℕ) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.IsStrictlyPrimalFeasible (fun _ ↦ 1) := by
  rw [StandardLP.isStrictlyPrimalFeasible_iff]
  refine ⟨?_, fun _ ↦ zero_lt_one⟩
  funext i
  have hdiff := hardA_mulVec_sub_base K r u (fun _ ↦ 1) i
  have hbase := congrFun (hardBaseA_mulVec_ones K) i
  simp only [hardLP, IntLP.toStandardLP_A, IntLP.toStandardLP_b]
  split_ifs at hdiff <;> linarith

/-- Every `hardLP K r u` is strictly dual feasible with `y₀ = 0`, `s₀ = hardC K > 0`. -/
theorem hardLP_strictlyDualFeasible (K : ℕ) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.IsStrictlyDualFeasible 0 (fun j ↦ (hardC K j : ℝ)) := by
  rw [StandardLP.isStrictlyDualFeasible_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · funext j
    rw [IntLP.toStandardLP_A, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
      IntLP.toStandardLP_c]
    rfl
  · dsimp only [hardC]; split_ifs <;> norm_num

/-- Every `hardLP K r u` has a nonempty optimal set `𝒫𝒟*`. -/
theorem hardLP_optimalSet_nonempty (K : ℕ) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.optimalSet.Nonempty :=
  StandardLP.strong_duality_nonempty_optimalSet
    ⟨fun _ ↦ 1, (hardLP_strictlyPrimalFeasible K r u).toFeasible⟩
    ⟨0, fun j ↦ (hardC K j : ℝ), (hardLP_strictlyDualFeasible K r u).toFeasible⟩

/-- Exact dual Newton right-hand side at `(s₀ = hardC K, μ₀ = 1, z⁰ = 0)`:
BOTH `dualNewtonGrad` and `dualNewtonGradLiteral` equal `-e_r` (strictly orthogonal for
`r = 0` vs `r = 1`!). -/
theorem hardLP_dualNewtonGrad_eq (K : ℕ) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.dualNewtonGrad (fun j ↦ (hardC K j : ℝ)) 1 =
      fun i ↦ if i = r then (-1 : ℝ) else 0 := by
  funext i
  rw [StandardLP.dualNewtonGrad_eq]
  have hdiff := hardA_mulVec_sub_base K r u (fun j ↦ ((hardC K j : ℝ))⁻¹) i
  have hbase := congrFun (hardBaseA_mulVec_invC K) i
  have hc1 : (hardC K (flipCol1 K r u) : ℝ) = 1 := by
    fin_cases r <;> simp [hardC, flipCol1, show 2 + 4 * u.1 + 2 < 4 * K + 2 by omega,
      show 2 + 4 * u.1 + 1 < 4 * K + 2 by omega]
  have hc2 : (hardC K (flipCol2 K u) : ℝ) = 2 := by
    simp [hardC, flipCol2, show ¬ (2 + 4 * K + 4 * u.1 < 4 * K + 2) by omega]
  simp only [hardLP, IntLP.toStandardLP_A, IntLP.toStandardLP_b, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, div_one, one_mul]
  rw [hc1, hc2] at hdiff
  split_ifs at hdiff ⊢ <;> linarith

/-- Exact diagonal entries and off-diagonal bound of the 2×2 normal matrix `A S₀⁻² Aᵀ` for
`hardLP K r u`, proving `δ(s₀, 1) < 1/2` for ALL `K ≥ 1`! -/
theorem hardLP_dualProximity_lt_half {K : ℕ} (hK : 1 ≤ K) (r : Fin 2) (u : Fin K) :
    (hardLP K r u).toStandardLP.dualProximity (fun j ↦ (hardC K j : ℝ)) 1 < 1 / 2 := by
  set lp := (hardLP K r u).toStandardLP
  set s₀ : Fin (8 * K + 2) → ℝ := fun j ↦ (hardC K j : ℝ)
  set N : Matrix (Fin 2) (Fin 2) ℝ := lp.normalMatrix s₀
  have hs₀ : ∀ j, 0 < s₀ j := by
    have h := hardLP_strictlyDualFeasible K r u
    rw [StandardLP.isStrictlyDualFeasible_iff] at h
    exact h.2
  have hrank : lp.HasFullRowRank := hardLP_fullRowRank K r u
  -- Entry formula: `N i₁ i₂ = ∑ j, A i₁ j * A i₂ j * (s₀ j)⁻²`.
  have hN_apply (i₁ i₂ : Fin 2) :
      N i₁ i₂ = ∑ j : Fin (8 * K + 2),
        (hardA K r u i₁ j : ℝ) * (hardA K r u i₂ j : ℝ) * ((s₀ j) ^ 2)⁻¹ := by
    rw [show N = lp.normalMatrix s₀ from rfl, StandardLP.normalMatrix_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal]
    simp only [lp, hardLP, IntLP.toStandardLP_A, Matrix.transpose_apply, Matrix.map_apply]
    ring
  -- Diagonal entries `N i i = 2 + 5 K`.
  have hN_diag (i : Fin 2) : N i i = 2 + 5 * (K : ℝ) := by
    rw [hN_apply]
    have hsq (j : Fin (8 * K + 2)) :
        (hardA K r u i j : ℝ) * (hardA K r u i j : ℝ) * ((s₀ j) ^ 2)⁻¹ = ((s₀ j) ^ 2)⁻¹ := by
      have h1 := hardA_sq_one K r u i j
      rw [← sq, h1, one_mul]
    have hrew : ∑ j : Fin (8 * K + 2),
        (hardA K r u i j : ℝ) * (hardA K r u i j : ℝ) * ((s₀ j) ^ 2)⁻¹ =
        ∑ j : Fin (8 * K + 2), ((s₀ j) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ hsq j
    rw [hrew, sum_fin_8K2]
    have hsum_blk : ∑ q : Fin (2 * K),
        (((s₀ (blkIdx K q 0)) ^ 2)⁻¹ + ((s₀ (blkIdx K q 1)) ^ 2)⁻¹ +
          ((s₀ (blkIdx K q 2)) ^ 2)⁻¹ + ((s₀ (blkIdx K q 3)) ^ 2)⁻¹) =
        5 * (K : ℝ) := by
      have hterm (q : Fin (2 * K)) :
          (((s₀ (blkIdx K q 0)) ^ 2)⁻¹ + ((s₀ (blkIdx K q 1)) ^ 2)⁻¹ +
            ((s₀ (blkIdx K q 2)) ^ 2)⁻¹ + ((s₀ (blkIdx K q 3)) ^ 2)⁻¹) =
            if q.1 < K then (4 : ℝ) else 1 := by
        simp only [s₀, hardC_blkIdx]
        by_cases hq : q.1 < K <;> simp [hq] <;> norm_num
      have hcongr := Finset.sum_congr (s₁ := Finset.univ) rfl fun q _ ↦ hterm q
      rw [hcongr]
      have hsplit : ∑ q : Fin (2 * K), (if q.1 < K then (4 : ℝ) else 1) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * K) ↦ q.1 < K), (4 : ℝ) +
          ∑ q ∈ Finset.univ.filter (fun q : Fin (2 * K) ↦ ¬ q.1 < K), (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (2 * K) ↦ q.1 < K)]
        congr 1
        · exact Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
        · exact Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
      have hcard1 : (Finset.univ.filter (fun q : Fin (2 * K) ↦ q.1 < K)).card = K := by
        have hbij : Finset.univ.filter (fun q : Fin (2 * K) ↦ q.1 < K) =
            Finset.univ.map ⟨fun t : Fin K ↦ ⟨t.1, by omega⟩,
              fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * K) → ℕ) h)⟩ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hq ↦ ⟨⟨q.1, hq⟩, rfl⟩, fun ⟨t, ht⟩ ↦ by rw [← ht]; exact t.2⟩
        rw [hbij, Finset.card_map, Finset.card_fin]
      have hcard2 : (Finset.univ.filter (fun q : Fin (2 * K) ↦ ¬ q.1 < K)).card = K := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * K)))) (p := fun q : Fin (2 * K) ↦ q.1 < K)
        rw [hcard1, Finset.card_fin] at htot
        omega
      rw [hsplit, Finset.sum_const, Finset.sum_const, hcard1, hcard2]
      simp only [nsmul_eq_mul]
      ring
    rw [hsum_blk]
    simp [s₀, hardC]
    ring
  -- Off-diagonal entry `|N 0 1| ≤ 5/2`: base matrix has `0`, and flipping 2 entries changes
  -- the sum by at most `2 * 1 + 2 * (1/4) = 5/2`.
  have hN_off_abs : |N 0 1| ≤ 5 / 2 := by
    have hbase0 : ∑ j : Fin (8 * K + 2),
        (hardBaseA K 0 j : ℝ) * (hardBaseA K 1 j : ℝ) * ((s₀ j) ^ 2)⁻¹ = 0 := by
      rw [sum_fin_8K2]
      have hblk (q : Fin (2 * K)) :
          (hardBaseA K 0 (blkIdx K q 0) : ℝ) * (hardBaseA K 1 (blkIdx K q 0) : ℝ) *
              ((s₀ (blkIdx K q 0)) ^ 2)⁻¹ +
          (hardBaseA K 0 (blkIdx K q 1) : ℝ) * (hardBaseA K 1 (blkIdx K q 1) : ℝ) *
              ((s₀ (blkIdx K q 1)) ^ 2)⁻¹ +
          (hardBaseA K 0 (blkIdx K q 2) : ℝ) * (hardBaseA K 1 (blkIdx K q 2) : ℝ) *
              ((s₀ (blkIdx K q 2)) ^ 2)⁻¹ +
          (hardBaseA K 0 (blkIdx K q 3) : ℝ) * (hardBaseA K 1 (blkIdx K q 3) : ℝ) *
              ((s₀ (blkIdx K q 3)) ^ 2)⁻¹ = 0 := by
        rcases hardBaseA_blk_eval K 0 q with ⟨h00, h01, h02, h03⟩
        rcases hardBaseA_blk_eval K 1 q with ⟨h10, h11, h12, h13⟩
        simp only [s₀, hardC_blkIdx, h00, h01, h02, h03, h10, h11, h12, h13]
        simp
      rw [Finset.sum_eq_zero fun q _ ↦ hblk q, add_zero]
      simp [hardBaseA, s₀, hardC, Matrix.of_apply]
    have hdiff : N 0 1 = ∑ j : Fin (8 * K + 2),
        ((hardA K r u 0 j : ℝ) * (hardA K r u 1 j : ℝ) -
          (hardBaseA K 0 j : ℝ) * (hardBaseA K 1 j : ℝ)) * ((s₀ j) ^ 2)⁻¹ := by
      rw [hN_apply, ← sub_zero (∑ j, _), ← hbase0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    have hterm_le (j : Fin (8 * K + 2)) :
        |((hardA K r u 0 j : ℝ) * (hardA K r u 1 j : ℝ) -
          (hardBaseA K 0 j : ℝ) * (hardBaseA K 1 j : ℝ)) * ((s₀ j) ^ 2)⁻¹| ≤
          (if j = flipCol1 K r u then (2 : ℝ) else 0) +
          (if j = flipCol2 K u then (1 / 2 : ℝ) else 0) := by
      have habs_a (i : Fin 2) : |(hardA K r u i j : ℝ)| = 1 := by
        have h := hardA_sq_one K r u i j; rw [← sq_abs] at h
        nlinarith [abs_nonneg (hardA K r u i j : ℝ)]
      have habs_b (i : Fin 2) : |(hardBaseA K i j : ℝ)| = 1 := by
        have h := hardBaseA_sq_one K i j; rw [← sq_abs] at h
        nlinarith [abs_nonneg (hardBaseA K i j : ℝ)]
      by_cases h1 : j = flipCol1 K r u
      · subst h1
        have hne12 : flipCol1 K r u ≠ flipCol2 K u := by
          intro heq; have hv := congrArg Fin.val heq
          fin_cases r <;> simp [flipCol1, flipCol2] at hv <;> omega
        have hs1 : s₀ (flipCol1 K r u) = 1 := by
          fin_cases r <;> simp [s₀, hardC, flipCol1, show 2 + 4 * u.1 + 2 < 4 * K + 2 by omega,
            show 2 + 4 * u.1 + 1 < 4 * K + 2 by omega]
        simp only [↓reduceIte, hne12, add_zero, hs1]
        have htri := abs_sub ((hardA K r u 0 (flipCol1 K r u) : ℝ) *
            (hardA K r u 1 (flipCol1 K r u) : ℝ))
          ((hardBaseA K 0 (flipCol1 K r u) : ℝ) * (hardBaseA K 1 (flipCol1 K r u) : ℝ))
        simp only [abs_mul, habs_a, habs_b, mul_one, one_pow, inv_one] at htri ⊢
        linarith
      · by_cases h2 : j = flipCol2 K u
        · subst h2
          have hs2 : s₀ (flipCol2 K u) = 2 := by
            simp [s₀, hardC, flipCol2, show ¬ (2 + 4 * K + 4 * u.1 < 4 * K + 2) by omega]
          simp only [h1, ↓reduceIte, zero_add, hs2]
          have htri := abs_sub ((hardA K r u 0 (flipCol2 K u) : ℝ) *
              (hardA K r u 1 (flipCol2 K u) : ℝ))
            ((hardBaseA K 0 (flipCol2 K u) : ℝ) * (hardBaseA K 1 (flipCol2 K u) : ℝ))
          simp only [abs_mul, habs_a, habs_b, mul_one] at htri ⊢
          rw [abs_of_pos (by norm_num : (0 : ℝ) < ((2 : ℝ) ^ 2)⁻¹)]
          linarith
        · have h0 : hardA K r u 0 j = hardBaseA K 0 j := by simp [hardA, Matrix.of_apply, h1, h2]
          have h1' : hardA K r u 1 j = hardBaseA K 1 j := by simp [hardA, Matrix.of_apply, h1, h2]
          simp [h1, h2, h0, h1']
    calc |∑ j : Fin (8 * K + 2),
            ((hardA K r u 0 j : ℝ) * (hardA K r u 1 j : ℝ) -
              (hardBaseA K 0 j : ℝ) * (hardBaseA K 1 j : ℝ)) * ((s₀ j) ^ 2)⁻¹|
        ≤ ∑ j : Fin (8 * K + 2),
            |((hardA K r u 0 j : ℝ) * (hardA K r u 1 j : ℝ) -
              (hardBaseA K 0 j : ℝ) * (hardBaseA K 1 j : ℝ)) * ((s₀ j) ^ 2)⁻¹| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (8 * K + 2),
            ((if j = flipCol1 K r u then (2 : ℝ) else 0) +
              (if j = flipCol2 K u then (1 / 2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = 5 / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          norm_num
  -- Compute `δ(s₀, 1)² = (-e_r) ⬝ᵥ Δy = d / (d² - g²) < 1/4` via explicit 2×2 inverse.
  set d : ℝ := 2 + 5 * (K : ℝ)
  set g : ℝ := N 0 1
  have hN10 : N 1 0 = g := by
    have hsym := lp.normalMatrix_isSymm s₀
    exact congrFun (congrFun hsym 0) 1
  have hd_ge : (7 : ℝ) ≤ d := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    dsimp only [d]; linarith
  have hg_sq : g ^ 2 ≤ 25 / 4 := by
    rw [← sq_abs g]
    have h := pow_le_pow_left₀ (abs_nonneg g) hN_off_abs 2
    linarith [show (5 / 2 : ℝ) ^ 2 = 25 / 4 by norm_num]
  have hdet_pos : 0 < d ^ 2 - g ^ 2 := by nlinarith
  -- Explicit `dy` solving `N *ᵥ dy = dualNewtonGrad s₀ 1 = -e_r`.
  let dy : Fin 2 → ℝ :=
    if r = 0 then fun i ↦ if i = 0 then -d / (d ^ 2 - g ^ 2) else g / (d ^ 2 - g ^ 2)
    else fun i ↦ if i = 0 then g / (d ^ 2 - g ^ 2) else -d / (d ^ 2 - g ^ 2)
  have hNdy : N *ᵥ dy = lp.dualNewtonGrad s₀ 1 := by
    rw [hardLP_dualNewtonGrad_eq]
    have h00 : N 0 0 = d := hN_diag 0
    have h11 : N 1 1 = d := hN_diag 1
    have h01 : N 0 1 = g := rfl
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases fin2_cases r with rfl | rfl <;>
      rcases fin2_cases i with rfl | rfl
    · simp only [dy, h00, h01, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      field_simp [hdet_pos.ne']; ring
    · simp only [dy, hN10, h11, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      field_simp [hdet_pos.ne']; ring
    · simp only [dy, h00, h01, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        show (0 : Fin 2) ≠ 1 by decide]
      field_simp [hdet_pos.ne']; ring
    · simp only [dy, hN10, h11, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      field_simp [hdet_pos.ne']; ring
  have hdy_eq : lp.exactDualNewtonY s₀ 1 = dy := by
    rw [StandardLP.exactDualNewtonY_eq, ← hNdy, Matrix.mulVec_mulVec,
      lp.normalMatrix_inv_mul hs₀ hrank, Matrix.one_mulVec]
  -- `δ(s₀, 1)² = dy ⬝ᵥ (N *ᵥ dy) = d / (d² - g²) < 1/4`.
  have hprox_sq : lp.dualProximity s₀ 1 ^ 2 = d / (d ^ 2 - g ^ 2) := by
    rw [StandardLP.dualProximity_eq, euclidNorm_sq]
    have hquad := lp.normalMatrix_quadForm_eq s₀ dy
    have hterm_eq : ∑ j : Fin (8 * K + 2), (lp.scaledDualNewtonS s₀ 1 j) ^ 2 =
        dy ⬝ᵥ (N *ᵥ dy) := by
      rw [hquad]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [StandardLP.scaledDualNewtonS_apply, StandardLP.exactDualNewtonS_eq, hdy_eq,
        Pi.neg_apply, mul_neg, neg_sq]
    rw [hterm_eq, hNdy, hardLP_dualNewtonGrad_eq]
    simp only [dotProduct, Fin.sum_univ_two]
    fin_cases r <;> simp [dy] <;> ring
  have hsq_lt : lp.dualProximity s₀ 1 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [hprox_sq, div_lt_iff₀ hdet_pos]
    nlinarith
  nlinarith [lp.dualProximity_nonneg s₀ 1]

/-- **Refutation of Lemma 3, bullet 2 (`lem: block1`, `main.tex:685`) — Quantitative Lower Bound**:
Let `K ≥ 1`, `n = 8K + 2`, `ε ∈ [0, 1/2)`. Suppose a `T`-query quantum algorithm `alg` with
coherent QRAM access to the full KP-tree of `A` prepares, for every valid standing-hypothesis
integer LP instance `(lp, y₀, s₀)` of size `(2, 8K + 2)` with `r = dualNewtonGrad s₀ 1 ≠ 0`, a
state whose target-register amplitude on the dual-residual coordinates `(0, 1)` matches `|r⟩`
within error `ε` (specifically, the projection onto output event `isCoord0` has Euclidean norm
`≥ 1 - ε` when `r = (-1, 0)` and `≤ ε` when `r = (0, -1)`). Then:
`((1 - 2ε) / 4) * √K ≤ T`. -/
theorem lemma_block1_bullet2_lower_bound {K T : ℕ} {Work : Type*}
    [Fintype Work] [DecidableEq Work] (hK : 1 ≤ K) {ε : ℝ}
    (alg : QRAMQueryAlgo (KPTreeAddr 2 (8 * K + 2)) ℝ Work T)
    (isCoord0 : KPTreeAddr 2 (8 * K + 2) × Work → Prop) [DecidablePred isCoord0]
    (hspec : ∀ (lp : IntLP 2 (8 * K + 2)) (x₀ : Fin (8 * K + 2) → ℝ)
      (y₀ : Fin 2 → ℝ) (s₀ : Fin (8 * K + 2) → ℝ),
      lp.toStandardLP.HasFullRowRank →
      lp.toStandardLP.IsStrictlyPrimalFeasible x₀ →
      lp.toStandardLP.IsStrictlyDualFeasible y₀ s₀ →
      lp.toStandardLP.optimalSet.Nonempty →
      lp.toStandardLP.dualProximity s₀ 1 < 1 / 2 →
      let rVec := lp.toStandardLP.dualNewtonGrad s₀ 1
      let P0 (ψ : EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work)) :
          EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work) :=
        WithLp.toLp 2 fun p ↦ if isCoord0 p then ψ.ofLp p else 0
      (rVec = (fun i ↦ if i = 0 then (-1 : ℝ) else 0) →
        1 - ε ≤ ‖P0 (alg.evalState (kpTreeTable lp.toStandardLP.A))‖) ∧
      (rVec = (fun i ↦ if i = 1 then (-1 : ℝ) else 0) →
        ‖P0 (alg.evalState (kpTreeTable lp.toStandardLP.A))‖ ≤ ε)) :
    ((1 - 2 * ε) / 4) * √(K : ℝ) ≤ (T : ℝ) := by
  classical
  set tab₀ := kpTreeTable ((hardBaseA K).map (Int.cast : ℤ → ℝ))
  let tabR (r : Fin 2) (u : Fin K) := kpTreeTable ((hardA K r u).map (Int.cast : ℤ → ℝ))
  -- For fixed `r`, the modified address sets for `u : Fin K` are pairwise disjoint (all internal
  -- KP-tree nodes are invariant and the 2 flipped leaf addresses live in distinct 4-blocks).
  have hdisj (r : Fin 2) : ∀ u₁ u₂ : Fin K, u₁ ≠ u₂ →
      ∀ a : KPTreeAddr 2 (8 * K + 2), tabR r u₁ a = tab₀ a ∨ tabR r u₂ a = tab₀ a := by
    intro u₁ u₂ hne a
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    cases a with
    | inr intAddr =>
      exact h1 (kpTreeTable_internal_eq_of_sq_eq
        (fun i j ↦ by simp [hardA_sq_one, hardBaseA_sq_one]) intAddr)
    | inl p =>
      rcases p with ⟨i, j⟩
      have hj1 : j = flipCol1 K r u₁ ∨ j = flipCol2 K u₁ := by
        by_contra hnot
        push Not at hnot
        apply h1
        simp [tabR, tab₀, kpTreeTable, hardA, Matrix.of_apply, hnot.1, hnot.2]
      have hj2 : j = flipCol1 K r u₂ ∨ j = flipCol2 K u₂ := by
        by_contra hnot
        push Not at hnot
        apply h2
        simp [tabR, tab₀, kpTreeTable, hardA, Matrix.of_apply, hnot.1, hnot.2]
      rcases hj1 with rfl | rfl <;> rcases hj2 with hEq | hEq
      · have hv := congrArg Fin.val hEq
        fin_cases r <;> simp [flipCol1] at hv <;> exact hne (Fin.ext (by omega))
      · have hv := congrArg Fin.val hEq
        fin_cases r <;> simp [flipCol1, flipCol2] at hv <;> omega
      · have hv := congrArg Fin.val hEq
        fin_cases r <;> simp [flipCol1, flipCol2] at hv <;> omega
      · have hv := congrArg Fin.val hEq
        simp [flipCol2] at hv
        exact hne (Fin.ext (by omega))
  -- Apply BBBV to `r = 0` and `r = 1` to extract `u₀, u₁ : Fin K` with small disturbance.
  have hexists_small (r : Fin 2) :
      ∃ u : Fin K, ‖alg.evalState (tabR r u) - alg.evalState tab₀‖ ≤ 2 * (T : ℝ) / √(K : ℝ) := by
    have hsum := bbbv_hybrid_sum_sq_le alg tab₀ (tabR r) (hdisj r)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hsqrt_pos : (0 : ℝ) < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
    by_contra hall
    push Not at hall
    have hsq_gt (u : Fin K) :
        4 * (T : ℝ) ^ 2 / (K : ℝ) < ‖alg.evalState (tabR r u) - alg.evalState tab₀‖ ^ 2 := by
      have hpos_rhs : 0 ≤ 2 * (T : ℝ) / √(K : ℝ) := by positivity
      have hsq := sq_lt_sq' (by linarith [hpos_rhs, hall u]) (hall u)
      have hr : (2 * (T : ℝ) / √(K : ℝ)) ^ 2 = 4 * (T : ℝ) ^ 2 / (K : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hK_pos.le]; ring
      linarith
    have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hne_univ fun u _ ↦ hsq_gt u
    have hconst : ∑ _u : Fin K, (4 * (T : ℝ) ^ 2 / (K : ℝ)) = 4 * (T : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hK_pos.ne']
    linarith
  obtain ⟨u₀, hu₀⟩ := hexists_small 0
  obtain ⟨u₁, hu₁⟩ := hexists_small 1
  -- Triangle inequality between `tabR 0 u₀` and `tabR 1 u₁`.
  have hdist : ‖alg.evalState (tabR 0 u₀) - alg.evalState (tabR 1 u₁)‖ ≤
      4 * (T : ℝ) / √(K : ℝ) := by
    have hsplit : alg.evalState (tabR 0 u₀) - alg.evalState (tabR 1 u₁) =
        (alg.evalState (tabR 0 u₀) - alg.evalState tab₀) -
          (alg.evalState (tabR 1 u₁) - alg.evalState tab₀) := by abel
    rw [hsplit]
    calc ‖(alg.evalState (tabR 0 u₀) - alg.evalState tab₀) -
            (alg.evalState (tabR 1 u₁) - alg.evalState tab₀)‖
        ≤ ‖alg.evalState (tabR 0 u₀) - alg.evalState tab₀‖ +
            ‖alg.evalState (tabR 1 u₁) - alg.evalState tab₀‖ := norm_sub_le _ _
      _ ≤ 2 * (T : ℝ) / √(K : ℝ) + 2 * (T : ℝ) / √(K : ℝ) := add_le_add hu₀ hu₁
      _ = 4 * (T : ℝ) / √(K : ℝ) := by ring
  -- Apply `hspec` to the valid standing-hypothesis instances `hardLP K 0 u₀` and `hardLP K 1 u₁`.
  let P0 (ψ : EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work)) :
      EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work) :=
    WithLp.toLp 2 fun p ↦ if isCoord0 p then ψ.ofLp p else 0
  have hspec0 := (hspec (hardLP K 0 u₀) (fun _ ↦ 1) 0 (fun j ↦ (hardC K j : ℝ))
    (hardLP_fullRowRank K 0 u₀) (hardLP_strictlyPrimalFeasible K 0 u₀)
    (hardLP_strictlyDualFeasible K 0 u₀) (hardLP_optimalSet_nonempty K 0 u₀)
    (hardLP_dualProximity_lt_half hK 0 u₀)).1 (hardLP_dualNewtonGrad_eq K 0 u₀)
  have hspec1 := (hspec (hardLP K 1 u₁) (fun _ ↦ 1) 0 (fun j ↦ (hardC K j : ℝ))
    (hardLP_fullRowRank K 1 u₁) (hardLP_strictlyPrimalFeasible K 1 u₁)
    (hardLP_strictlyDualFeasible K 1 u₁) (hardLP_optimalSet_nonempty K 1 u₁)
    (hardLP_dualProximity_lt_half hK 1 u₁)).2 (hardLP_dualNewtonGrad_eq K 1 u₁)
  -- Non-expansiveness of the orthogonal projection `P0`:
  -- `1 - 2ε ≤ ‖P0 ψ₀‖ - ‖P0 ψ₁‖ ≤ ‖P0 (ψ₀ - ψ₁)‖ ≤ ‖ψ₀ - ψ₁‖`.
  have hP0_sub (ψ₀ ψ₁ : EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work)) :
      P0 ψ₀ - P0 ψ₁ = P0 (ψ₀ - ψ₁) := by
    ext p; simp only [P0, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> simp
  have hP0_le (ψ : EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work)) : ‖P0 ψ‖ ≤ ‖ψ‖ := by
    have hsq : ‖P0 ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp only [P0]; split_ifs
      · exact le_rfl
      · simp
    nlinarith [norm_nonneg (P0 ψ), norm_nonneg ψ]
  have hlower : 1 - 2 * ε ≤ 4 * (T : ℝ) / √(K : ℝ) := by
    have hrev : ‖P0 (alg.evalState (tabR 0 u₀))‖ - ‖P0 (alg.evalState (tabR 1 u₁))‖ ≤
        ‖P0 (alg.evalState (tabR 0 u₀)) - P0 (alg.evalState (tabR 1 u₁))‖ :=
      sub_le_iff_le_add.mpr (by
        have h := norm_add_le (P0 (alg.evalState (tabR 0 u₀)) - P0 (alg.evalState (tabR 1 u₁)))
          (P0 (alg.evalState (tabR 1 u₁)))
        simpa [sub_add_cancel] using h)
    rw [hP0_sub] at hrev
    have hle1 := hP0_le (alg.evalState (tabR 0 u₀) - alg.evalState (tabR 1 u₁))
    have h0' : 1 - ε ≤ ‖P0 (alg.evalState (tabR 0 u₀))‖ := by
      simpa [P0, tabR, hardLP, IntLP.toStandardLP_A] using hspec0
    have h1' : ‖P0 (alg.evalState (tabR 1 u₁))‖ ≤ ε := by
      simpa [P0, tabR, hardLP, IntLP.toStandardLP_A] using hspec1
    linarith
  have hsqrt_pos : (0 : ℝ) < √(K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hmul := (le_div_iff₀ hsqrt_pos).mp hlower
  linarith

/-- **Refutation of Lemma 3, bullet 2 (`lem: block1`, `main.tex:685`) — No Polylogarithmic Bound**:
There do NOT exist constants `C > 0` and `d : ℕ` such that for every `K ≥ 1` (with `n = 8K + 2`
and `ε = 1/4`), some QRAM algorithm making at most `C * (Real.log (n / ε)) ^ d` queries prepares
`|r⟩` to accuracy `ε = 1/4` across all valid standing-hypothesis integer LP instances of size
`(2, n)`. -/
theorem lemma_block1_bullet2_refuted_no_polylog :
    ¬ ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ K : ℕ, 1 ≤ K →
        ∃ (T : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
          (alg : QRAMQueryAlgo (KPTreeAddr 2 (8 * K + 2)) ℝ Work T)
          (isCoord0 : KPTreeAddr 2 (8 * K + 2) × Work → Prop) (_ : DecidablePred isCoord0),
          (T : ℝ) ≤ C * (Real.log (((8 * K + 2 : ℕ) : ℝ) / (1 / 4 : ℝ))) ^ d ∧
          ∀ (lp : IntLP 2 (8 * K + 2)) (x₀ : Fin (8 * K + 2) → ℝ)
            (y₀ : Fin 2 → ℝ) (s₀ : Fin (8 * K + 2) → ℝ),
            lp.toStandardLP.HasFullRowRank →
            lp.toStandardLP.IsStrictlyPrimalFeasible x₀ →
            lp.toStandardLP.IsStrictlyDualFeasible y₀ s₀ →
            lp.toStandardLP.optimalSet.Nonempty →
            lp.toStandardLP.dualProximity s₀ 1 < 1 / 2 →
            let rVec := lp.toStandardLP.dualNewtonGrad s₀ 1
            let P0 (ψ : EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work)) :
                EuclideanSpace ℂ (KPTreeAddr 2 (8 * K + 2) × Work) :=
              WithLp.toLp 2 fun p ↦ if isCoord0 p then ψ.ofLp p else 0
            (rVec = (fun i ↦ if i = 0 then (-1 : ℝ) else 0) →
              1 - (1 / 4 : ℝ) ≤ ‖P0 (alg.evalState (kpTreeTable lp.toStandardLP.A))‖) ∧
            (rVec = (fun i ↦ if i = 1 then (-1 : ℝ) else 0) →
              ‖P0 (alg.evalState (kpTreeTable lp.toStandardLP.A))‖ ≤ (1 / 4 : ℝ)) := by
  rintro ⟨C, d, hC, hall⟩
  -- For all `K ≥ 1`, `((1 - 2*(1/4))/4) * √K = (1/8) * √K ≤ C * (log (4*(8K+2)))^d`.
  have hineq (K : ℕ) (hK : 1 ≤ K) :
      (1 / 8 : ℝ) * √(K : ℝ) ≤ C * (Real.log (((8 * K + 2 : ℕ) : ℝ) / (1 / 4 : ℝ))) ^ d := by
    obtain ⟨T, Work, _, _, alg, isCoord0, _, hT_le, hspec⟩ := hall K hK
    have hlb := lemma_block1_bullet2_lower_bound hK alg isCoord0 hspec
    linarith
  -- Use `isLittleO_log_rpow_rpow_atTop` (since `log^d x = o(x^(1/2))`) to derive a contradiction.
  have hlittle := isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isLittleO_iff] at hlittle
  have hconst_pos : (0 : ℝ) < 1 / (64 * C) := by positivity
  have hev := hlittle hconst_pos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let K : ℕ := max 1 (Nat.ceil M)
  have hK1 : 1 ≤ K := le_max_left 1 _
  set X : ℝ := ((8 * K + 2 : ℕ) : ℝ) / (1 / 4 : ℝ)
  have hX_ge : M ≤ X := by
    have hKM : M ≤ (K : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 (Nat.ceil M))
    have hXK : (K : ℝ) ≤ X := by
      dsimp only [X]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      push_cast
      linarith
    exact hKM.trans hXK
  have hX_le : X ≤ 40 * (K : ℝ) := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    dsimp only [X]; push_cast; linarith
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    dsimp only [X]; push_cast; linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX_ge1
  have hbound := hM X hX_ge
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogX_nn _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hbound
  have hsqrt_le : √X ≤ 7 * √(K : ℝ) := by
    have hsq : √X ^ 2 ≤ (7 * √(K : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      linarith [hX_le, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg K]
  have hupper : C * (Real.log X) ^ d ≤ (7 / 64 : ℝ) * √(K : ℝ) := by
    calc C * (Real.log X) ^ d
        ≤ C * (1 / (64 * C) * √X) := mul_le_mul_of_nonneg_left hbound hC.le
      _ = (1 / 64 : ℝ) * √X := by field_simp [hC.ne']
      _ ≤ (1 / 64 : ℝ) * (7 * √(K : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = (7 / 64 : ℝ) * √(K : ℝ) := by ring
  have hlb : (1 / 8 : ℝ) * √(K : ℝ) ≤ C * (Real.log X) ^ d := hineq K hK1
  have hsqrtK_pos : (0 : ℝ) < √(K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK1)
  linarith

/-- Unconditional non-degenerate standing-hypothesis witness for the Lemma 3 bullet 2
refutation (`K = 1`, `m = 2`, `n = 10`): `hardLP 1 0 0` is a dense `±1` full-row-rank integer
LP that is strictly primal and dual feasible, has nonempty `𝒫𝒟*`, satisfies `δ(s₀, 1) < 1/2`,
and has nonzero residual `r = (-1, 0)`. -/
theorem hardLP_standing_hyps_nonvacuity :
    ∃ (lp : IntLP 2 10) (x₀ : Fin 10 → ℝ) (y₀ : Fin 2 → ℝ) (s₀ : Fin 10 → ℝ),
      lp.toStandardLP.HasFullRowRank ∧
      lp.toStandardLP.IsStrictlyPrimalFeasible x₀ ∧
      lp.toStandardLP.IsStrictlyDualFeasible y₀ s₀ ∧
      lp.toStandardLP.optimalSet.Nonempty ∧
      lp.toStandardLP.dualProximity s₀ 1 < 1 / 2 ∧
      lp.toStandardLP.dualNewtonGrad s₀ 1 ≠ 0 := by
  refine ⟨hardLP 1 0 ⟨0, by omega⟩, fun _ ↦ 1, 0, fun j ↦ (hardC 1 j : ℝ),
    hardLP_fullRowRank 1 0 ⟨0, by omega⟩,
    hardLP_strictlyPrimalFeasible 1 0 ⟨0, by omega⟩,
    hardLP_strictlyDualFeasible 1 0 ⟨0, by omega⟩,
    hardLP_optimalSet_nonempty 1 0 ⟨0, by omega⟩,
    hardLP_dualProximity_lt_half le_rfl 0 ⟨0, by omega⟩, ?_⟩
  rw [hardLP_dualNewtonGrad_eq]
  intro h0
  have h := congrFun h0 0
  simp at h

end Papers.arxiv_2512_04510
