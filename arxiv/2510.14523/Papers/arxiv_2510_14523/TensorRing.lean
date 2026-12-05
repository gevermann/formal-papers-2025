module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.Defs

/-!
# Tensor Ring Model: Cyclic Matrix Product and True Pure-Interaction Monomials

Formalizes the Tensor Ring (TR) model definition, cyclic trace expansion, and true prior
predictive moment monomial formulas from the Section 4.2 remark and Appendix A.4
(`app:tensor_ring`) of *On the Identifiability of Tensor Ranks via Prior Predictive Matching*
(`arXiv:2510.14523v2`):

* Canonical cyclic-trace Tensor Ring model (`trCoreMatrix`, `trRate`, `trRate_eq_sum_prod`,
  `trRate_eq_rateOfFactors`, `IsTRPrior`, `measurable_trRate`, `memLp_trRate`).
* General TR pure-interaction monomial theorem (`trAlpha`, `trMonomial`, `tr_rateMean`,
  `tr_obsMean_sq`, `tr_rateCov`, `tr_pureTerm_rate`, `tr_pureTerm_obs`).
* True singleton and adjacent-pair pure-term formulas (`tr_obsPureTerm_singleton_true`,
  `tr_obsPureTerm_adj_true`) correcting the asymmetric `r_p^2` and missing-square discrepancies
  in `lem:TR-moments`.

Direct rank identifiability (`tr_xi_eq_rank`, `trDirectLogLinearSystem`) and circulant DFT
invertibility (`thm_TR_ident`) live in `Papers.arxiv_2510_14523.TensorRingIdentifiability`;
disproofs and the `StandardBorelSpace` joint non-vacuity witness live in
`Papers.arxiv_2510_14523.TensorRingWitness`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Canonical Tensor Ring Rate via Cyclic Matrix Trace -/

section TRModel

/-- Index set for entries of TR core `p`: `(left bond, physical index, right bond)`. -/
abbrev TRCoreIdx {M : ℕ} [NeZero M] (r N : Fin M → ℕ) (p : Fin M) : Type :=
  Fin (r (p - 1)) × Fin (N p) × Fin (r p)

/-- Tuple of all `M` cyclic TR bond indices `s : (ℓ : Fin M) → Fin (r ℓ)`. -/
abbrev TRBondTuple {M : ℕ} (r : Fin M → ℕ) : Type :=
  (ℓ : Fin M) → Fin (r ℓ)

/-- Factor-index projection `idxMap` for the TR model: `(i, s) ↦ (s (p - 1), i p, s p)`. -/
def trIdxMap {M : ℕ} [NeZero M] (r N : Fin M → ℕ) (p : Fin M)
    (i : TensorIndex N) (s : TRBondTuple r) : TRCoreIdx r N p :=
  (s (p - 1), i p, s p)

theorem trIdxMap_def {M : ℕ} [NeZero M] (r N : Fin M → ℕ) :
    trIdxMap r N = fun p i s ↦ (s (p - 1), i p, s p) := by rfl

@[simp, grind =]
theorem trIdxMap_apply {M : ℕ} [NeZero M] (r N : Fin M → ℕ) (p : Fin M)
    (i : TensorIndex N) (s : TRBondTuple r) :
    trIdxMap r N p i s = (s (p - 1), i p, s p) := by rfl

theorem trIdxMap_eq_iff {M : ℕ} [NeZero M] {r N : Fin M → ℕ} {p : Fin M}
    {i j : TensorIndex N} {s s' : TRBondTuple r} :
    trIdxMap r N p i s = trIdxMap r N p j s' ↔
      s (p - 1) = s' (p - 1) ∧ i p = j p ∧ s p = s' p := by
  simp [trIdxMap_apply, Prod.ext_iff]

/-- Matrix slice `Θ^{(p)}_{i_p} ∈ ℝ^{r_{p-1} × r_p}` of TR core `p` at physical index `ip`. -/
def trCoreMatrix {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (p : Fin M) (ip : Fin (N p)) (ω : Ω) :
    Matrix (Fin (r (p - 1))) (Fin (r p)) ℝ :=
  Matrix.of fun a b ↦ θ p (a, ip, b) ω

theorem trCoreMatrix_def {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (p : Fin M) (ip : Fin (N p)) (ω : Ω) :
    trCoreMatrix θ p ip ω = Matrix.of fun a b ↦ θ p (a, ip, b) ω := by rfl

@[simp, grind =]
theorem trCoreMatrix_apply {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (p : Fin M) (ip : Fin (N p)) (ω : Ω)
    (a : Fin (r (p - 1))) (b : Fin (r p)) :
    trCoreMatrix θ p ip ω a b = θ p (a, ip, b) ω := by rfl

/-- Right bond mode index after multiplying the first `k ≤ M` TR cores (`0 ↦ -1`, `k + 1 ↦ k`). -/
abbrev trChainRight {M : ℕ} [NeZero M] : (k : ℕ) → k ≤ M → Fin M
  | 0, _ => -1
  | k + 1, hk => ⟨k, hk⟩

theorem trChainRight_pred_eq {M : ℕ} [NeZero M] (k : ℕ) (hk : k + 1 ≤ M) :
    trChainRight k (Nat.le_of_succ_le hk) = ⟨k, hk⟩ - 1 := by
  cases k with
  | zero =>
    change (-1 : Fin M) = (0 : Fin M) - 1
    rw [zero_sub]
  | succ m =>
    change (⟨m, Nat.le_of_succ_le hk⟩ : Fin M) = ⟨m + 1, hk⟩ - 1
    refine eq_sub_of_add_eq (Fin.ext ?_)
    change (m + 1 % M) % M = m + 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hk]

theorem trChainRight_last {M : ℕ} [NeZero M] : trChainRight M le_rfl = -1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  subst hm
  change (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = -1
  refine eq_neg_iff_add_eq_zero.mpr (Fin.ext ?_)
  change (m + 1 % (m + 1)) % (m + 1) = 0
  cases m with
  | zero => rfl
  | succ k => rw [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.mod_self]

/-- Cyclic chain product `∏_{p < k} Θ^{(p)}_{i_p}` of shape `r (-1) × r (trChainRight k hk)`. -/
def trChainProd {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    (k : ℕ) → (hk : k ≤ M) → Matrix (Fin (r (-1))) (Fin (r (trChainRight k hk))) ℝ
  | 0, _ => (1 : Matrix (Fin (r (-1))) (Fin (r (-1))) ℝ)
  | k + 1, hk =>
    trChainProd θ i ω k (Nat.le_of_succ_le hk) *
      (trCoreMatrix θ ⟨k, hk⟩ (i ⟨k, hk⟩) ω).reindex
        (finCongr (congrArg r (trChainRight_pred_eq k hk).symm)) (Equiv.refl _)

private lemma trChainProd_zero {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω)
    (h0 : 0 ≤ M) :
    trChainProd θ i ω 0 h0 = (1 : Matrix (Fin (r (-1))) (Fin (r (-1))) ℝ) := rfl

private lemma trChainProd_succ {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω)
    (k : ℕ) (hk : k + 1 ≤ M) :
    trChainProd θ i ω (k + 1) hk =
      trChainProd θ i ω k (Nat.le_of_succ_le hk) *
        (trCoreMatrix θ ⟨k, hk⟩ (i ⟨k, hk⟩) ω).reindex
          (finCongr (congrArg r (trChainRight_pred_eq k hk).symm)) (Equiv.refl _) := rfl

/-- Canonical Tensor Ring rate tensor defined as the trace of the cyclic matrix product:
`η_i = Tr(Θ^{(0)}_{i_0} Θ^{(1)}_{i_1} ⋯ Θ^{(M-1)}_{i_{M-1}})`. -/
def trRate {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) : ℝ :=
  Matrix.trace ((trChainProd θ i ω M le_rfl).reindex (Equiv.refl _)
    (finCongr (congrArg r trChainRight_last)))

theorem trRate_def {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    trRate θ i ω = Matrix.trace ((trChainProd θ i ω M le_rfl).reindex (Equiv.refl _)
      (finCongr (congrArg r trChainRight_last))) := by rfl

private def trPrefLeft {M : ℕ} [NeZero M] (r : Fin M → ℕ) (k : ℕ)
    (a : Fin (r (-1))) (s : (ℓ : {ℓ : Fin M // ℓ.1 + 1 < k}) → Fin (r ℓ.1))
    (p : {p : Fin M // p.1 < k}) : Fin (r (p.1 - 1)) :=
  if hp0 : p.1.1 = 0 then
    Fin.cast (congrArg r (by rw [show p.1 = 0 from Fin.ext hp0, zero_sub])) a
  else
    Fin.cast (congrArg r (show (⟨p.1.1 - 1, by have := p.1.2; omega⟩ : Fin M) = p.1 - 1 from
      eq_sub_of_add_eq (Fin.ext (by
        have h1m : (1 : Fin M).1 = 1 := by
          rw [Fin.val_one']
          exact Nat.mod_eq_of_lt (by have := p.1.2; omega)
        rw [Fin.val_add, h1m, Fin.val_mk,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0), Nat.mod_eq_of_lt p.1.2]))))
      (s ⟨⟨p.1.1 - 1, by have := p.1.2; omega⟩, by dsimp; have := p.2; omega⟩)

private def trPrefRight {M : ℕ} [NeZero M] (r : Fin M → ℕ) (k : ℕ) (hk : k ≤ M)
    (b : Fin (r (trChainRight k hk)))
    (s : (ℓ : {ℓ : Fin M // ℓ.1 + 1 < k}) → Fin (r ℓ.1))
    (p : {p : Fin M // p.1 < k}) : Fin (r p.1) :=
  if hpk : p.1.1 + 1 = k then
    Fin.cast (congrArg r (by
      cases k with
      | zero => omega
      | succ m => exact Fin.ext (by change m = p.1.1; omega))) b
  else
    s ⟨p.1, by have := p.2; omega⟩

@[instance_reducible]
private def trPrefTuple_unique {M k : ℕ} (hk : k ≤ 1) (r : Fin M → ℕ) :
    Unique ((ℓ : {ℓ : Fin M // ℓ.1 + 1 < k}) → Fin (r ℓ.1)) :=
  ⟨⟨fun ℓ ↦ False.elim (by have := ℓ.2; omega)⟩,
   fun _ ↦ funext fun ℓ ↦ False.elim (by have := ℓ.2; omega)⟩

private lemma trChainProd_apply_eq {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    ∀ (k : ℕ) (hk : k + 1 ≤ M) (a : Fin (r (-1)))
      (b : Fin (r (trChainRight (k + 1) hk))),
      trChainProd θ i ω (k + 1) hk a b =
        ∑ s : (ℓ : {ℓ : Fin M // ℓ.1 + 1 < k + 1}) → Fin (r ℓ.1),
          ∏ p : {p : Fin M // p.1 < k + 1},
            θ p.1 (trPrefLeft r (k + 1) a s p, i p.1, trPrefRight r (k + 1) hk b s p) ω := by
  intro k
  induction k with
  | zero =>
    intro hk a b
    rw [trChainProd_succ, trChainProd_zero]
    erw [Matrix.one_mul]
    have hLHS :
        ((trCoreMatrix θ ⟨0, hk⟩ (i ⟨0, hk⟩) ω).reindex
          (finCongr (congrArg r (trChainRight_pred_eq 0 hk).symm)) (Equiv.refl _)) a b =
          θ ⟨0, hk⟩ (Fin.cast (congrArg r (trChainRight_pred_eq 0 hk)) a, i ⟨0, hk⟩, b) ω := rfl
    rw [hLHS]
    have := trPrefTuple_unique (Nat.le_refl 1) r
    rw [Fintype.sum_unique]
    let e1 : {p : Fin M // p.1 < 1} ≃ Fin 1 :=
      ⟨fun _ ↦ 0, fun _ ↦ ⟨⟨0, hk⟩, Nat.zero_lt_one⟩,
       fun p ↦ Subtype.ext (Fin.ext (by change (0 : ℕ) = p.1.1; have := p.2; omega)),
       fun x ↦ Fin.ext (by change (0 : ℕ) = x.1; have := x.2; omega)⟩
    rw [Fintype.prod_equiv e1 _ (fun _ ↦
      θ ⟨0, hk⟩ (Fin.cast (congrArg r (trChainRight_pred_eq 0 hk)) a, i ⟨0, hk⟩, b) ω)
      fun p ↦ ?_]
    · simp
    · have hp : p = ⟨⟨0, hk⟩, Nat.zero_lt_one⟩ :=
        Subtype.ext (Fin.ext (by change p.1.1 = 0; have := p.2; omega))
      subst hp
      rfl
  | succ m ih =>
    intro hk a b
    have hk1 : m + 1 ≤ M := Nat.le_of_succ_le hk
    rw [trChainProd_succ]
    erw [Matrix.mul_apply]
    simp_rw [ih hk1 a, Finset.sum_mul]
    have hRHS : ∀ x : Fin (r (trChainRight (m + 1) hk1)),
        ((trCoreMatrix θ ⟨m + 1, hk⟩ (i ⟨m + 1, hk⟩) ω).reindex
          (finCongr (congrArg r (trChainRight_pred_eq (m + 1) hk).symm))
          (Equiv.refl _)) x b =
          θ ⟨m + 1, hk⟩
            (Fin.cast (congrArg r (trChainRight_pred_eq (m + 1) hk)) x,
              i ⟨m + 1, hk⟩, b) ω := fun _ ↦ rfl
    simp_rw [hRHS]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let eK : ((ℓ : {ℓ : Fin M // ℓ.1 + 1 < m + 2}) → Fin (r ℓ.1)) ≃
        ((ℓ : {ℓ : Fin M // ℓ.1 + 1 < m + 1}) → Fin (r ℓ.1)) ×
          Fin (r (trChainRight (m + 1) hk1)) :=
      { toFun := fun s ↦ (fun ℓ ↦ s ⟨ℓ.1, by have := ℓ.2; omega⟩,
          s ⟨⟨m, hk1⟩, by dsimp; omega⟩)
        invFun := fun p ℓ ↦
          if hlt : ℓ.1.1 + 1 < m + 1 then p.1 ⟨ℓ.1, hlt⟩
          else Fin.cast (congrArg r (Fin.ext (by
            dsimp [trChainRight]; have := ℓ.2; omega))) p.2
        left_inv := fun s ↦ funext fun ℓ ↦ by
          by_cases hlt : ℓ.1.1 + 1 < m + 1
          · simp [hlt]
          · have hℓ' : (⟨⟨m, hk1⟩, by dsimp; omega⟩ :
                {ℓ : Fin M // ℓ.1 + 1 < m + 2}) = ℓ :=
              Subtype.ext (Fin.ext (by have := ℓ.2; dsimp; omega))
            simp only [hlt, ↓reduceDIte]
            exact Fin.ext (by
              rw [Fin.val_cast]
              exact congrArg (fun x ↦ (s x).1) hℓ')
        right_inv := fun p ↦ Prod.ext (funext fun ℓ ↦ by simp [ℓ.2]) (by
          have hnot : ¬ ((⟨m, hk1⟩ : Fin M).1 + 1 < m + 1) := by dsimp; omega
          simp only [hnot, ↓reduceDIte]
          exact Fin.ext (by simp)) }
    refine (Fintype.sum_equiv eK _ _ fun s ↦ ?_).symm
    let eP : {p : Fin M // p.1 < m + 2} ≃ Option {p : Fin M // p.1 < m + 1} :=
      { toFun := fun p ↦ if hlt : p.1.1 < m + 1 then some ⟨p.1, hlt⟩ else none
        invFun := fun o ↦ match o with
          | some p => ⟨p.1, Nat.lt_succ_of_lt p.2⟩
          | none => ⟨⟨m + 1, hk⟩, Nat.lt_succ_self (m + 1)⟩
        left_inv := fun p ↦ by
          by_cases hlt : p.1.1 < m + 1
          · simp [hlt]
          · simp only [hlt, ↓reduceDIte]
            exact Subtype.ext (Fin.ext (by change m + 1 = p.1.1; have := p.2; omega))
        right_inv := fun o ↦ by cases o with | none => simp | some v => simp [v.2] }
    refine (Fintype.prod_equiv eP _ (fun o ↦ match o with
      | some p => θ p.1 (trPrefLeft r (m + 1) a (eK s).1 p, i p.1,
          trPrefRight r (m + 1) hk1 (eK s).2 (eK s).1 p) ω
      | none => θ ⟨m + 1, hk⟩
          (Fin.cast (congrArg r (trChainRight_pred_eq (m + 1) hk)) (eK s).2,
            i ⟨m + 1, hk⟩, b) ω) fun p ↦ ?_).trans ?_
    · by_cases hlt : p.1.1 < m + 1
      · simp only [eP, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
        congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
        · by_cases hp0 : p.1.1 = 0
          · simp [trPrefLeft, hp0]
          · simp [trPrefLeft, hp0, eK]
        · by_cases hpm : p.1.1 + 1 = m + 1
          · have hidx : (⟨p.1, by have := p.2; omega⟩ : {ℓ : Fin M // ℓ.1 + 1 < m + 2}) =
                ⟨⟨m, hk1⟩, by dsimp; omega⟩ :=
              Subtype.ext (Fin.ext (by change p.1.1 = m; omega))
            simp only [trPrefRight, hpm, show m + 1 ≠ m + 2 from by omega, ↓reduceDIte,
              Fin.val_cast, eK, Equiv.coe_fn_mk]
            exact congrArg (fun x ↦ (s x).1) hidx
          · have hpm' : p.1.1 ≠ m := by omega
            have hpm2' : p.1.1 ≠ m + 1 := by omega
            simp [trPrefRight, hpm', hpm2', eK]
      · have hp : p = ⟨⟨m + 1, hk⟩, Nat.lt_succ_self (m + 1)⟩ :=
          Subtype.ext (Fin.ext (by change p.1.1 = m + 1; have := p.2; omega))
        subst hp
        have hnot : ¬ ((⟨m + 1, hk⟩ : Fin M).1 < m + 1) := by dsimp; omega
        simp only [eP, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
        congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
        · have hidx : (⟨⟨m + 1 - 1, by omega⟩, by dsimp; omega⟩ :
              {ℓ : Fin M // ℓ.1 + 1 < m + 2}) = ⟨⟨m, hk1⟩, by dsimp; omega⟩ :=
            Subtype.ext (Fin.ext (by simp))
          simp only [trPrefLeft, show (m + 1 : ℕ) ≠ 0 from Nat.succ_ne_zero m, ↓reduceDIte,
            eK, Equiv.coe_fn_mk]
          exact congrArg (fun x ↦ (s x).1) hidx
        · simp [trPrefRight]
    · rw [Fintype.prod_option, mul_comm]

/-- Expansion of the cyclic matrix trace as a sum over all cyclic bond tuples (`eq:TR-expansion`):
`trRate θ i ω = ∑ s : ((ℓ : Fin M) → Fin (r ℓ)), ∏ p : Fin M, θ p (s (p - 1), i p, s p) ω`. -/
theorem trRate_eq_sum_prod {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    trRate θ i ω = ∑ s : TRBondTuple r, ∏ p : Fin M, θ p (s (p - 1), i p, s p) ω := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  subst hm
  have hdiag : ∀ a : Fin (r (-1)),
      ((trChainProd θ i ω (m + 1) le_rfl).reindex (Equiv.refl _)
        (finCongr (congrArg r trChainRight_last))) a a =
        trChainProd θ i ω (m + 1) le_rfl a (Fin.cast (congrArg r trChainRight_last.symm) a) :=
    fun _ ↦ rfl
  rw [trRate_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, hdiag, trChainProd_apply_eq θ i ω m le_rfl]
  rw [← Fintype.sum_prod_type']
  have hm1_val : (-1 : Fin (m + 1)).1 = m := congrArg Fin.val trChainRight_last.symm
  let eK : TRBondTuple r ≃
      Fin (r (-1)) × ((ℓ : {ℓ : Fin (m + 1) // ℓ.1 + 1 < m + 1}) → Fin (r ℓ.1)) :=
    { toFun := fun s ↦ (s (-1), fun ℓ ↦ s ℓ.1)
      invFun := fun p ℓ ↦
        if hlt : ℓ.1 + 1 < m + 1 then p.2 ⟨ℓ, hlt⟩
        else Fin.cast (congrArg r (Fin.ext (by
          change (-1 : Fin (m + 1)).1 = ℓ.1; rw [hm1_val]; omega))) p.1
      left_inv := fun s ↦ funext fun ℓ ↦ by
        by_cases hlt : ℓ.1 + 1 < m + 1
        · simp [hlt]
        · have hℓ : (-1 : Fin (m + 1)) = ℓ :=
            Fin.ext (by change (-1 : Fin (m + 1)).1 = ℓ.1; rw [hm1_val]; omega)
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by rw [Fin.val_cast]; exact congrArg (fun x ↦ (s x).1) hℓ)
      right_inv := fun p ↦ Prod.ext (by
        have hnot : ¬ ((-1 : Fin (m + 1)).1 + 1 < m + 1) := by rw [hm1_val]; omega
        simp only [hnot, ↓reduceDIte]
        exact Fin.ext (by simp)) (funext fun ℓ ↦ by simp [ℓ.2]) }
  refine (Fintype.sum_equiv eK _ _ fun s ↦ ?_).symm
  let eP : Fin (m + 1) ≃ {p : Fin (m + 1) // p.1 < m + 1} :=
    ⟨fun p ↦ ⟨p, p.2⟩, fun p ↦ p.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.prod_equiv eP (fun p ↦ θ p (s (p - 1), i p, s p) ω) _ fun p ↦ ?_
  congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
  · by_cases hp0 : p.1 = 0
    · have hp_eq : p = 0 := Fin.ext hp0
      subst hp_eq
      simp only [trPrefLeft, eK, eP, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceDIte, Fin.val_cast]
      exact congrArg (fun x ↦ (s x).1) (zero_sub (1 : Fin (m + 1)))
    · simp only [trPrefLeft, eK, eP, Equiv.coe_fn_mk, hp0, ↓reduceDIte, Fin.val_cast]
      refine congrArg (fun x ↦ (s x).1) (eq_sub_of_add_eq (Fin.ext ?_)).symm
      have h1m : (1 : Fin (m + 1)).1 = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by have := p.2; omega)
      rw [Fin.val_add, h1m, Fin.val_mk,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hp0), Nat.mod_eq_of_lt p.2]
  · by_cases hpm : p.1 = m
    · have hp1 : p = -1 := Fin.ext (by rw [hm1_val]; omega)
      simp only [trPrefRight, eP, eK, Equiv.coe_fn_mk, hpm, ↓reduceDIte, Fin.val_cast]
      exact congrArg (fun x ↦ (s x).1) hp1
    · simp [trPrefRight, eP, eK, hpm]

/-- Equivalence between `trRate` and the generic `rateOfFactors` framework. -/
theorem trRate_eq_rateOfFactors {Ω : Type*} {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    trRate θ i ω = rateOfFactors θ (trIdxMap r N) i ω := by
  rw [trRate_eq_sum_prod, rateOfFactors_def]; rfl

/-- Prior assumption for the Tensor Ring model. -/
abbrev IsTRPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ) (μ σSq : Fin M → ℝ) : Prop :=
  IsFactorPrior P (TRCoreIdx r N) θ μ σSq

theorem measurable_trRate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
    {μ σSq : Fin M → ℝ} (hθ : IsTRPrior P N r θ μ σSq) (i : TensorIndex N) :
    Measurable (trRate θ i) := by
  rw [show trRate θ i = rateOfFactors θ (trIdxMap r N) i from
    funext (trRate_eq_rateOfFactors θ i)]
  exact measurable_rateOfFactors hθ (trIdxMap r N) i

theorem memLp_trRate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
    {μ σSq : Fin M → ℝ} (hθ : IsTRPrior P N r θ μ σSq) (i : TensorIndex N) :
    MemLp (trRate θ i) 2 P := by
  rw [show trRate θ i = rateOfFactors θ (trIdxMap r N) i from
    funext (trRate_eq_rateOfFactors θ i)]
  exact memLp_rateOfFactors hθ (trIdxMap r N) i

end TRModel

/-! ### 2. True General TR Monomial Theorem and Mean -/

section TRMonomials

/-- Rank exponent `α_ℓ(S) = 2 - 1{ℓ ∈ S ∨ ℓ + 1 ∈ S}` for cyclic TR link `ℓ : Fin M`. -/
def trAlpha {M : ℕ} [NeZero M] (S : Finset (Fin M)) (ℓ : Fin M) : ℕ :=
  if ℓ ∈ S ∨ (ℓ + 1) ∈ S then 1 else 2

theorem trAlpha_def {M : ℕ} [NeZero M] (S : Finset (Fin M)) (ℓ : Fin M) :
    trAlpha S ℓ = if ℓ ∈ S ∨ (ℓ + 1) ∈ S then 1 else 2 := by rfl

@[simp, grind =]
theorem trAlpha_empty {M : ℕ} [NeZero M] (ℓ : Fin M) :
    trAlpha (∅ : Finset (Fin M)) ℓ = 2 := by
  simp [trAlpha_def]

/-- True general TR pure-interaction monomial:
`trMonomial r μ σSq S = (∏ ℓ, r_ℓ ^ (trAlpha S ℓ)) * (∏ p ∈ S, σ_p^2) * (∏ p ∉ S, μ_p^2)`. -/
def trMonomial {M : ℕ} [NeZero M] (r : Fin M → ℕ) (μ σSq : Fin M → ℝ)
    (S : Finset (Fin M)) : ℝ :=
  (∏ ℓ : Fin M, (r ℓ : ℝ) ^ (trAlpha S ℓ)) *
    (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2)

theorem trMonomial_def {M : ℕ} [NeZero M] (r : Fin M → ℕ) (μ σSq : Fin M → ℝ)
    (S : Finset (Fin M)) :
    trMonomial r μ σSq S =
      (∏ ℓ : Fin M, (r ℓ : ℝ) ^ (trAlpha S ℓ)) *
        (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2) := by rfl

theorem trMonomial_ne_zero {M : ℕ} [NeZero M] {r : Fin M → ℕ} {μ σSq : Fin M → ℝ}
    {S : Finset (Fin M)} (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0) (hσ : ∀ p ∈ S, σSq p ≠ 0) :
    trMonomial r μ σSq S ≠ 0 := by
  rw [trMonomial_def]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (hr ℓ).ne'))
    (Finset.prod_ne_zero_iff.mpr hσ))
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero 2 (hμ p))

/-- Marginal mean of the TR rate tensor: `E[η_i] = ∏ k, r_k * μ_k`. -/
theorem tr_rateMean {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
    {μ σSq : Fin M → ℝ} (hθ : IsTRPrior P N r θ μ σSq) (i : TensorIndex N) :
    ∫ ω, trRate θ i ω ∂P = ∏ k : Fin M, (r k : ℝ) * μ k := by
  rw [show (fun ω ↦ trRate θ i ω) = fun ω ↦ rateOfFactors θ (trIdxMap r N) i ω from
      funext (trRate_eq_rateOfFactors θ i),
    general_rateMean hθ (trIdxMap r N) i, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_mul_distrib]
  simp

/-- Squared marginal observation mean (`eq:TR-mean-sq`):
`(E[Y_i])^2 = (∏ k, r_k * μ_k)^2`. -/
theorem tr_obsMean_sq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} [NeZero M] {N r : Fin M → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
    (i : TensorIndex N) :
    (∫ ω, Y i ω ∂P) ^ 2 = (∏ k : Fin M, (r k : ℝ) * μ k) ^ 2 := by
  rw [hobs.obsMean_eq_rateMean i, tr_rateMean hθ i]

private lemma tr_count_eq_zero_of_not_subset {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {T : Finset (Fin M)} {i j : TensorIndex N} (hT : ¬ T ⊆ sharedModes i j) :
    (∑ s : TRBondTuple r, ∑ s' : TRBondTuple r,
      if ∀ p ∈ T, trIdxMap r N p i s = trIdxMap r N p j s' then (1 : ℝ) else 0) = 0 := by
  rw [Finset.not_subset] at hT
  rcases hT with ⟨p, hpT, hpS⟩
  have hij : i p ≠ j p := by simpa [mem_sharedModes_iff] using hpS
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
  have hne : ¬ ∀ q ∈ T, trIdxMap r N q i s = trIdxMap r N q j s' := fun h ↦
    hij ((trIdxMap_eq_iff.mp (h p hpT)).2.1)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]

private lemma tr_count_eq_prod_alpha_of_subset {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {T : Finset (Fin M)} {i j : TensorIndex N} (hT : T ⊆ sharedModes i j) :
    (∑ s : TRBondTuple r, ∑ s' : TRBondTuple r,
      if ∀ p ∈ T, trIdxMap r N p i s = trIdxMap r N p j s' then (1 : ℝ) else 0) =
      ∏ ℓ : Fin M, (r ℓ : ℝ) ^ (trAlpha T ℓ) := by
  have hiff : ∀ s s' : TRBondTuple r,
      (∀ p ∈ T, trIdxMap r N p i s = trIdxMap r N p j s') ↔
        (∀ ℓ : Fin M, (ℓ ∈ T ∨ (ℓ + 1) ∈ T) → s ℓ = s' ℓ) := by
    intro s s'
    refine ⟨fun h ℓ hℓ ↦ ?_, fun h p hp ↦ ?_⟩
    · rcases hℓ with h1 | h2
      · exact (trIdxMap_eq_iff.mp (h ℓ h1)).2.2
      · exact (add_sub_cancel_right ℓ 1) ▸ (trIdxMap_eq_iff.mp (h (ℓ + 1) h2)).1
    · rw [trIdxMap_eq_iff]
      refine ⟨h (p - 1) (Or.inr (by rwa [sub_add_cancel])),
        (mem_sharedModes_iff i j p).mp (hT hp), h p (Or.inl hp)⟩
  let e : (TRBondTuple r × TRBondTuple r) ≃ ((ℓ : Fin M) → Fin (r ℓ) × Fin (r ℓ)) :=
    ⟨fun p ℓ ↦ (p.1 ℓ, p.2 ℓ), fun p ↦ (fun ℓ ↦ (p ℓ).1, fun ℓ ↦ (p ℓ).2),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ s : TRBondTuple r, ∑ s' : TRBondTuple r,
      if ∀ p ∈ T, trIdxMap r N p i s = trIdxMap r N p j s' then (1 : ℝ) else 0) =
      ∑ p : (ℓ : Fin M) → Fin (r ℓ) × Fin (r ℓ), ∏ ℓ : Fin M,
        (if (ℓ ∈ T ∨ (ℓ + 1) ∈ T) → (p ℓ).1 = (p ℓ).2 then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [if_congr (hiff p.1 p.2) rfl rfl]
    by_cases hcond : ∀ ℓ : Fin M, (ℓ ∈ T ∨ (ℓ + 1) ∈ T) → p.1 ℓ = p.2 ℓ
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
      exact (Finset.prod_eq_one fun ℓ _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hcond ℓ))).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
      push Not at hcond
      rcases hcond with ⟨ℓ, hℓ1, hℓ2⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ ℓ)
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hℓ2 (h hℓ1)))).symm
  rw [hsum, ← Fintype.prod_sum fun ℓ (x : Fin (r ℓ) × Fin (r ℓ)) ↦
      if (ℓ ∈ T ∨ (ℓ + 1) ∈ T) → x.1 = x.2 then (1 : ℝ) else 0]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.sum_prod_type, trAlpha_def]
  by_cases hℓ : ℓ ∈ T ∨ (ℓ + 1) ∈ T <;> simp [hℓ, sq]

/-- Rate covariance decomposition for the TR model:
`Cov(η_i, η_j) = ∑_{∅ ≠ T ⊆ sharedModes i j} trMonomial r μ σSq T`. -/
theorem tr_rateCov {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
    {μ σSq : Fin M → ℝ} (hθ : IsTRPrior P N r θ μ σSq) (i j : TensorIndex N) :
    cov[trRate θ i, trRate θ j; P] =
      ∑ T ∈ (sharedModes i j).powerset.filter Finset.Nonempty, trMonomial r μ σSq T := by
  rw [show trRate θ i = rateOfFactors θ (trIdxMap r N) i from
      funext (trRate_eq_rateOfFactors θ i),
    show trRate θ j = rateOfFactors θ (trIdxMap r N) j from
      funext (trRate_eq_rateOfFactors θ j),
    general_rateCov_eq_sum_nonempty hθ (trIdxMap r N) i j]
  trans ∑ T ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
      if T ⊆ sharedModes i j then trMonomial r μ σSq T else 0
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hcnt : (∑ s : TRBondTuple r, ∑ s' : TRBondTuple r,
        if ∀ p ∈ T, trIdxMap r N p i s = trIdxMap r N p j s' then (1 : ℝ) else 0) =
        if T ⊆ sharedModes i j then ∏ ℓ : Fin M, (r ℓ : ℝ) ^ trAlpha T ℓ else 0 := by
      by_cases hT : T ⊆ sharedModes i j
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hT)]
        convert tr_count_eq_prod_alpha_of_subset hT
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hT h)]
        convert tr_count_eq_zero_of_not_subset hT
    convert congrArg (· * (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) hcnt
    by_cases hT : T ⊆ sharedModes i j
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hT),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hT), trMonomial_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hT h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hT h), zero_mul, zero_mul]
  · rw [← Finset.sum_filter]; congr 1; ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]; tauto

private lemma pureTerm_congr_tr {α : Type*} {C₁ C₂ : Finset α → ℝ} {S : Finset α}
    (h : ∀ T ⊆ S, C₁ T = C₂ T) : pureTerm C₁ S = pureTerm C₂ S := by
  rw [pureTerm_def, pureTerm_def]
  exact Finset.sum_congr rfl fun T hT ↦ by rw [h T (Finset.mem_powerset.mp hT)]

/-- General TR rate monomial formula for any nonempty mode set `S`. -/
theorem tr_pureTerm_rate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} [NeZero M] {N r : Fin M → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
    {μ σSq : Fin M → ℝ} (hθ : IsTRPrior P N r θ μ σSq) (hN : ∀ m, 2 ≤ N m)
    {S : Finset (Fin M)} (hS : S.Nonempty) (C_rate : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_rate T = cov[trRate θ i, trRate θ j; P]) :
    pureTerm C_rate S = trMonomial r μ σSq S := by
  have hcongr : pureTerm C_rate S =
      pureTerm (fun T ↦ ∑ U ∈ T.powerset.filter Finset.Nonempty, trMonomial r μ σSq U) S := by
    refine pureTerm_congr_tr fun T hTS ↦ ?_
    obtain ⟨i, j, hij⟩ := exists_pair_sharedModes hN T
    rw [hC T hTS i j hij, tr_rateCov hθ i j, (isExactSharing_def T i j).mp hij]
  rw [hcongr]
  exact pureTerm_of_eq_sum_nonempty (fun _ ↦ rfl) hS

/-- General TR observable monomial formula: for any nonempty proper subset `S ⊂ Finset.univ`,
`pureTerm C_obs S = trMonomial r μ σSq S`. -/
theorem tr_pureTerm_obs {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} [NeZero M] {N r : Fin M → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) {S : Finset (Fin M)} (hS : S.Nonempty) (hSsub : S ⊂ Finset.univ)
    (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs S = trMonomial r μ σSq S :=
  tr_pureTerm_rate hθ hN hS C_obs fun T hTS i j hij ↦ by
    rw [hC T hTS i j hij, hobs.obsCov_eq_rateCov
      (ne_of_sharedModes_ssubset (lt_of_le_of_lt hTS hSsub) ((isExactSharing_def T i j).mp hij))]

private lemma ssubset_univ_of_card_lt_tr {M : ℕ} {S : Finset (Fin M)} (h : S.card < M) :
    S ⊂ Finset.univ :=
  Finset.ssubset_univ_iff.mpr fun heq ↦ by have hc := congrArg Finset.card heq; simp at hc; omega

private lemma fin_one_ne_zero_of_two_le {M : ℕ} [NeZero M] (hM : 2 ≤ M) : (1 : Fin M) ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  change 1 % M = 0 at h1
  rw [Nat.mod_eq_of_lt hM] at h1
  omega

private lemma fin_add_one_ne_zero_of_three_le {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    (1 : Fin M) + 1 ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M),
    Nat.mod_eq_of_lt (by omega : 2 < M)] at hv
  omega

/-- True singleton pure interaction term for `M ≥ 3`:
`v_{p} = (∏_{k ∉ {p-1, p}} r_k^2) * r_{p-1} * r_p * σ_p^2 * ∏_{k ≠ p} μ_k^2`
(correcting the paper's erroneous `r_p^2` exponent in `eq:TR-singleton`). -/
theorem tr_obsPureTerm_singleton_true {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} [NeZero M] (hM : 3 ≤ M) {N r : Fin M → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) (p : Fin M) :
    pureTerm C_obs {p} =
      (∏ k ∈ Finset.univ \ ({p - 1, p} : Finset (Fin M)), (r k : ℝ) ^ 2) *
        (r (p - 1) : ℝ) * (r p : ℝ) * σSq p * ∏ k ∈ Finset.univ \ {p}, μ k ^ 2 := by
  have hsub : ({p} : Finset (Fin M)) ⊂ Finset.univ := ssubset_univ_of_card_lt_tr (by simp; omega)
  rw [tr_pureTerm_obs hθ hobs hN (Finset.singleton_nonempty p) hsub C_obs
    (fun T hT ↦ hC T (lt_of_le_of_lt hT hsub)), trMonomial_def, Finset.prod_singleton]
  have h10 : (1 : Fin M) ≠ 0 := fin_one_ne_zero_of_two_le (by omega)
  have hne : p - 1 ≠ p := fun h ↦
    h10 (add_left_cancel (by rw [add_zero]; exact (sub_eq_iff_eq_add.mp h).symm))
  have hsplit : (∏ ℓ : Fin M, (r ℓ : ℝ) ^ (trAlpha {p} ℓ)) =
      (∏ k ∈ Finset.univ \ ({p - 1, p} : Finset (Fin M)), (r k : ℝ) ^ 2) *
        (r (p - 1) : ℝ) * (r p : ℝ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ ({p - 1, p} : Finset (Fin M))),
      Finset.prod_pair hne]
    have h1 : trAlpha ({p} : Finset (Fin M)) (p - 1) = 1 := by simp [trAlpha_def]
    have h2 : trAlpha ({p} : Finset (Fin M)) p = 1 := by simp [trAlpha_def]
    rw [h1, h2, pow_one, pow_one]
    have hrest : (∏ k ∈ Finset.univ \ ({p - 1, p} : Finset (Fin M)),
        (r k : ℝ) ^ trAlpha {p} k) =
        ∏ k ∈ Finset.univ \ ({p - 1, p} : Finset (Fin M)), (r k : ℝ) ^ 2 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hk
      have hk1 : k + 1 ≠ p := fun h ↦ hk.1 (eq_sub_of_add_eq h)
      simp [trAlpha_def, hk.2, hk1]
    rw [hrest]; ring
  rw [hsplit]

/-- True adjacent-pair pure interaction term for `M ≥ 3`:
`v_{p, p+1} = (∏_{k ∉ {p-1, p, p+1}} r_k^2) * r_{p-1} * r_p * r_{p+1} * σ_p^2 * σ_{p+1}^2 *`
`∏_{k ∉ {p, p+1}} μ_k^2` (correcting the missing `r_k^2` factors for `k ∉ {p-1, p, p+1}`). -/
theorem tr_obsPureTerm_adj_true {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} [NeZero M] (hM : 3 ≤ M) {N r : Fin M → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) (p : Fin M) :
    pureTerm C_obs {p, p + 1} =
      (∏ k ∈ Finset.univ \ ({p - 1, p, p + 1} : Finset (Fin M)), (r k : ℝ) ^ 2) *
        (r (p - 1) : ℝ) * (r p : ℝ) * (r (p + 1) : ℝ) *
        σSq p * σSq (p + 1) * ∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), μ k ^ 2 := by
  have h10 : (1 : Fin M) ≠ 0 := fin_one_ne_zero_of_two_le (by omega)
  have h11 : (1 : Fin M) + 1 ≠ 0 := fin_add_one_ne_zero_of_three_le hM
  have hp_pp1 : p ≠ p + 1 := fun h ↦ h10 (add_left_cancel (by rw [add_zero]; exact h.symm))
  have hm1_p : p - 1 ≠ p := fun h ↦
    h10 (add_left_cancel (by rw [add_zero]; exact (sub_eq_iff_eq_add.mp h).symm))
  have hm1_pp1 : p - 1 ≠ p + 1 := fun h ↦ by
    have h' := sub_eq_iff_eq_add.mp h
    rw [add_assoc] at h'
    exact h11 (add_left_cancel (h'.symm.trans (add_zero p).symm))
  have hsub : ({p, p + 1} : Finset (Fin M)) ⊂ Finset.univ :=
    ssubset_univ_of_card_lt_tr (by rw [Finset.card_pair hp_pp1]; omega)
  rw [tr_pureTerm_obs hθ hobs hN (Finset.insert_nonempty p {p + 1}) hsub C_obs
    (fun T hT ↦ hC T (lt_of_le_of_lt hT hsub)), trMonomial_def, Finset.prod_pair hp_pp1]
  have hsplit : (∏ ℓ : Fin M, (r ℓ : ℝ) ^ (trAlpha {p, p + 1} ℓ)) =
      (∏ k ∈ Finset.univ \ ({p - 1, p, p + 1} : Finset (Fin M)), (r k : ℝ) ^ 2) *
        (r (p - 1) : ℝ) * (r p : ℝ) * (r (p + 1) : ℝ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ ({p - 1, p, p + 1} : Finset (Fin M)))]
    have hm1_notin : p - 1 ∉ ({p, p + 1} : Finset (Fin M)) := by
      simp [hm1_p, hm1_pp1]
    rw [Finset.prod_insert hm1_notin, Finset.prod_pair hp_pp1]
    have ha1 : trAlpha ({p, p + 1} : Finset (Fin M)) (p - 1) = 1 := by simp [trAlpha_def]
    have ha2 : trAlpha ({p, p + 1} : Finset (Fin M)) p = 1 := by simp [trAlpha_def]
    have ha3 : trAlpha ({p, p + 1} : Finset (Fin M)) (p + 1) = 1 := by simp [trAlpha_def]
    rw [ha1, ha2, ha3, pow_one, pow_one, pow_one]
    have hrest : (∏ k ∈ Finset.univ \ ({p - 1, p, p + 1} : Finset (Fin M)),
        (r k : ℝ) ^ trAlpha {p, p + 1} k) =
        ∏ k ∈ Finset.univ \ ({p - 1, p, p + 1} : Finset (Fin M)), (r k : ℝ) ^ 2 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hk
      have hk1 : k + 1 ≠ p := fun h ↦ hk.1 (eq_sub_of_add_eq h)
      have hk2 : k + 1 ≠ p + 1 := fun h ↦ hk.2.1 (add_right_cancel h)
      simp [trAlpha_def, hk.2.1, hk.2.2, hk1, hk2]
    rw [hrest]; ring
  rw [hsplit]; ring

end TRMonomials

end Papers.arxiv_2510_14523
