module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2507_10980.Ultrametric

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finset.NoncommProd
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Behavioral Equations, Coinductive Semantics, and Extended Structure Maps

Formalizes Section 4 and Subsection 4.1 of `arXiv:2507.10980`:
- Probabilistic Kleene automata `PKAAutomaton Γ S` and the behavioral operator `τ`.
- Depth-congruence shift theorem (`extendSR_sub_agreeDepth`), the sharp repair of Lemma
  `lem:contractive` (`tau_dist_le_half_of_eq_totalMass` and `tauProb_contractingWith`), and the
  counterexample `lem_contractive_counterexample` on unrestricted signed measures.
- Coinductive semantics `sem` via Banach's fixed point theorem (`eq:semantics`) and the total-mass
  identity `evalUniv_comp_semHom` (`eq:evalisone`).
- Extended structure map `structTree` (`θ_A`), finite tree induction, variable support invariant
  `structTree_vars`, Lemma `lem:transcomp`, and Lemma `lem:iteratestruct`.
-/

open MeasureTheory Function
open scoped NNReal

public section

namespace Papers.arxiv_2507_10980

/-! ## Probabilistic Kleene Automata `PKAAutomaton Γ S` and Behavioral Operator `τ` -/

/-- A probabilistic Kleene automaton with angelic nondeterminism `(S, θ)` over alphabet `Γ`
(`main.tex:125, 198, 482`). Each transition `step s ∈ ℝ[ε, Γ × S]` is a finite-support
probability distribution in `𝒟(ℕ × (ℕ^S)^Γ)` under `phiEquiv`. -/
@[ext]
structure PKAAutomaton (Γ S : Type*) where
  /-- Transition polynomial `θ(s)` on indeterminates `none` (`ε`) and `some (a, t)` (`a • t`). -/
  step : S → MvPolynomial (Option (Γ × S)) ℝ
  /-- Every monomial coefficient of `θ(s)` is nonnegative. -/
  coeff_nonneg : ∀ (s : S) (m : Option (Γ × S) →₀ ℕ), 0 ≤ (step s).coeff m
  /-- The coefficients of `θ(s)` sum to `1`. -/
  eval_one : ∀ s : S, MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (step s) = 1

namespace PKAAutomaton

variable {Γ S : Type*}

/-- Canonical embedding `ℝ[ε, Γ · S] ↪ FS = ℝ[Σ* · ε, Σ* · S]`. -/
noncomputable def embedStep (Γ S : Type*) :
    MvPolynomial (Option (Γ × S)) ℝ →ₐ[ℝ] FreeSRAlgebra Γ S :=
  MvPolynomial.rename fun
    | none => Sum.inl 1
    | some (a, t) => Sum.inr (FreeMonoid.of a, t)

/-- `embedStep` sends the acceptance variable `none` (`ε`) to `Sum.inl 1`. -/
@[simp]
theorem embedStep_X_none (Γ S : Type*) :
    embedStep Γ S (MvPolynomial.X none) = MvPolynomial.X (Sum.inl 1) := by
  simp [embedStep]

/-- `embedStep` sends a transition variable `some (a, t)` to `Sum.inr (a, t)`. -/
@[simp]
theorem embedStep_X_some (Γ S : Type*) (a : Γ) (t : S) :
    embedStep Γ S (MvPolynomial.X (some (a, t))) =
      MvPolynomial.X (Sum.inr (FreeMonoid.of a, t)) := by
  simp [embedStep]

/-- The structure map `θ : S → FS` embedded into `FreeSRAlgebra Γ S` (`main.tex:482`). -/
noncomputable def struct (A : PKAAutomaton Γ S) (s : S) : FreeSRAlgebra Γ S :=
  embedStep Γ S (A.step s)

/-- `A.struct s` equals `embedStep Γ S (A.step s)`. -/
theorem struct_eq_embedStep (A : PKAAutomaton Γ S) (s : S) :
    A.struct s = embedStep Γ S (A.step s) := by rfl

/-- The unique `(Σ*, ℝ)`-algebra endomorphism `θ‡ : FS → FS` extending `A.struct`. -/
noncomputable def structMR (A : PKAAutomaton Γ S) :
    MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) (FreeSRAlgebra Γ S) :=
  extendSR A.struct

/-- Underlying `ℝ`-algebra endomorphism `θ‡ : FS →ₐ[ℝ] FS`. -/
noncomputable def structHom (A : PKAAutomaton Γ S) :
    FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
  A.structMR.toAlgHom

/-- `A.structHom` fixes every generator `w • ε` pointwise. -/
@[simp]
theorem structHom_X_inl (A : PKAAutomaton Γ S) (w : FreeMonoid Γ) :
    A.structHom (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) := by
  change A.structMR (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w)
  simp [structMR, MRAlgebra.eps]

/-- `A.structHom` maps `1 • s` to `A.struct s`. -/
@[simp]
theorem structHom_X_inr_one (A : PKAAutomaton Γ S) (s : S) :
    A.structHom (MvPolynomial.X (Sum.inr (1, s))) = A.struct s := by
  change A.structMR (MvPolynomial.X (Sum.inr (1, s))) = A.struct s
  simp [structMR]

/-- Every `Sum.inl w` variable of `A.struct s` has `w = 1`. -/
theorem struct_vars_inl (A : PKAAutomaton Γ S) (s : S) {w : FreeMonoid Γ}
    (hw : Sum.inl w ∈ (A.struct s).vars) : w = 1 := by
  obtain ⟨g, _, hg⟩ := MvPolynomial.mem_vars_rename _ (A.step s) hw
  cases g with
  | none => simpa using hg.symm
  | some p => simp at hg

/-- Every `Sum.inr (w, t)` variable of `A.struct s` has `w = FreeMonoid.of a` for some `a : Γ`. -/
theorem struct_vars_inr (A : PKAAutomaton Γ S) (s : S) {w : FreeMonoid Γ} {t : S}
    (hw : Sum.inr (w, t) ∈ (A.struct s).vars) : ∃ a : Γ, w = FreeMonoid.of a := by
  obtain ⟨g, _, hg⟩ := MvPolynomial.mem_vars_rename _ (A.step s) hw
  cases g with
  | none => simp at hg
  | some p =>
    rcases p with ⟨a, u⟩
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hg
    exact ⟨a, hg.1.symm⟩

/-- `oneHom Γ S (A.struct s) = 1`. -/
@[simp]
theorem oneHom_struct (A : PKAAutomaton Γ S) (s : S) :
    oneHom Γ S (A.struct s) = 1 := by
  have hcomp : ((oneHom Γ S).toAlgHom.comp (embedStep Γ S)) =
      MvPolynomial.aeval (fun _ : Option (Γ × S) ↦ (1 : ℝ)) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | ⟨a, t⟩) <;> simp [embedStep]
  change ((oneHom Γ S).toAlgHom.comp (embedStep Γ S)) (A.step s) = 1
  rw [hcomp]
  exact A.eval_one s

/-- The behavioral operator `τ(f) = f‡ ∘ θ` on `S → 𝒮(ℕ^(Σ*))` (`main.tex:485`). -/
noncomputable def tau (A : PKAAutomaton Γ S)
    (f : S → SignedMultisetMeasure Γ) : S → SignedMultisetMeasure Γ :=
  fun s ↦ extendSR f (A.struct s)

end PKAAutomaton

/-! ## Depth-Congruence Shift Theorem and Repaired `lem:contractive` -/

private lemma algHom_eq_of_eq_on_vars' {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (f g : MvPolynomial σ R →ₐ[R] A) {p : MvPolynomial σ R}
    (h : ∀ x ∈ p.vars, f (MvPolynomial.X x) = g (MvPolynomial.X x)) : f p = g p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, AlgHom.commutes]
  congr 1
  simp only [Finsupp.prod, map_prod, map_pow]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hmem : x ∈ p.vars := by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hx (MvPolynomial.mem_support_notMem_vars_zero hd hnot)
  rw [h x hmem]

/-- **Depth-congruence shift theorem (`main.tex:508`, repaired for differences `f - g`)**:
if `f s ≡_n g s` for all `s : S`, and every `S`-indeterminate `x • s` occurring in `p ∈ FS`
satisfies `m ≤ |x|`, then `f‡(p) ≡_{n + m} g‡(p)`. -/
theorem extendSR_sub_agreeDepth {Γ S : Type*} [Finite Γ]
    (f g : S → SignedMultisetMeasure Γ) {n m : ℕ} {p : FreeSRAlgebra Γ S}
    (hfg : ∀ s : S, agreeDepth (f s - g s) n)
    (hp : ∀ (x : FreeMonoid Γ) (s : S), Sum.inr (x, s) ∈ p.vars → m ≤ x.toList.length) :
    agreeDepth (extendSR f p - extendSR g p) (n + m) := by
  let I : Ideal (SignedMultisetMeasure Γ) := agreeDepthIdeal (n + m)
  let q : SignedMultisetMeasure Γ →ₐ[ℝ] SignedMultisetMeasure Γ ⧸ I := Ideal.Quotient.mkₐ ℝ I
  have heq : (q.comp (extendSR f).toAlgHom) p = (q.comp (extendSR g).toAlgHom) p := by
    refine algHom_eq_of_eq_on_vars' _ _ ?_
    rintro (w | ⟨x, s⟩) hv
    · simp
    · simp only [AlgHom.coe_comp, Function.comp_apply, MRAlgHom.coe_toAlgHom, extendSR_X_inr]
      change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
      rw [Ideal.Quotient.eq, mem_agreeDepthIdeal_iff, ← map_sub]
      exact agreeDepth_anti (Nat.add_le_add_left (hp x s hv) n) (agreeDepth_act x (hfg s))
  rw [← mem_agreeDepthIdeal_iff (n + m), ← Ideal.Quotient.eq]
  exact heq

/-- **Repaired Lemma `lem:contractive` on signed measures (`main.tex:501-504`)**:
for any `f, g : S → 𝒮(ℕ^(Σ*))` with equal total mass `∀ s, f(s)(ℕ^(Σ*)) = g(s)(ℕ^(Σ*))`,
`d(τ(f), τ(g)) ≤ (1 / 2) * d(f, g)`. -/
theorem tau_dist_le_half_of_eq_totalMass {Γ S : Type*} [Fintype Γ] [Fintype S]
    (A : PKAAutomaton Γ S) (f g : S → SignedMultisetMeasure Γ)
    (hmass : ∀ s : S, (f s).toSignedMeasure Set.univ = (g s).toSignedMeasure Set.univ) :
    dist (A.tau f) (A.tau g) ≤ (1 / 2 : ℝ) * dist f g := by
  classical
  by_cases heq : f = g
  · subst heq
    simp
  · have hpos : 0 < dist f g := dist_pos.mpr heq
    have hmem : ∃ s : S, dist (f s) (g s) = dist f g := by
      have hne : (Finset.univ : Finset S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact heq (funext fun s ↦ absurd (Finset.mem_univ s) (by simp [hempty]))
      obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun s ↦ dist (f s) (g s)) hne
      refine ⟨s, le_antisymm (dist_le_pi_dist f g s) ?_⟩
      rw [dist_pi_le_iff dist_nonneg]
      intro t
      exact hs t (Finset.mem_univ t)
    obtain ⟨s₀, hs₀⟩ := hmem
    have hne₀ : f s₀ - g s₀ ≠ 0 := by
      intro h0
      have hdist0 : dist (f s₀) (g s₀) = 0 := by
        rw [dist_signed_eq, h0, ultrametricNorm_zero]
      linarith
    have hex₀ : ∃ k : ℕ, ¬ agreeDepth (f s₀ - g s₀) k := by
      by_contra hall
      push Not at hall
      exact hne₀ ((ultrametricNorm_eq_zero_iff _).mp (ultrametricNorm_eq_zero_of_forall hall))
    let k := Nat.find hex₀
    have hdist_eq : dist f g = (1 / 2 : ℝ) ^ k := by
      rw [← hs₀, dist_signed_eq]
      exact ultrametricNorm_eq_pow_of_min (Nat.find_spec hex₀)
        (fun m hm ↦ not_not.mp (Nat.find_min hex₀ hm))
    have hk_pos : 0 < k := by
      by_contra hle
      have hk0 : Nat.find hex₀ = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      have h0 : agreeDepth (f s₀ - g s₀) 0 := by
        rw [agreeDepth_zero_iff, SignedMultisetMeasure.toSignedMeasure_sub, sub_apply,
          hmass s₀, sub_self]
      exact Nat.find_spec hex₀ (hk0.symm ▸ h0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk_pos)
    rw [hn] at hdist_eq
    have hagree_all : ∀ s : S, agreeDepth (f s - g s) n := by
      intro s
      rw [← ultrametricNorm_le_pow_succ_iff]
      calc ultrametricNorm (f s - g s)
          = dist (f s) (g s) := rfl
        _ ≤ dist f g := dist_le_pi_dist f g s
        _ = (1 / 2 : ℝ) ^ (n + 1) := hdist_eq
    rw [dist_pi_le_iff (by positivity)]
    intro s
    have hshift : agreeDepth (A.tau f s - A.tau g s) (n + 1) := by
      refine extendSR_sub_agreeDepth f g hagree_all fun x t hxt ↦ ?_
      obtain ⟨a, rfl⟩ := A.struct_vars_inr s hxt
      simp
    have hle : dist (A.tau f s) (A.tau g s) ≤ (1 / 2 : ℝ) ^ (n + 1 + 1) :=
      (ultrametricNorm_le_pow_succ_iff _ (n + 1)).mpr hshift
    rw [hdist_eq]
    simpa [pow_succ'] using hle

/-- **Counterexample for Lemma `lem:contractive` (`main.tex:501-504`)**:
without restricting to equal-total-mass signed measures (e.g. `𝒟(ℕ^(Σ*))`), `τ` is NOT
contractive on `S → 𝒮(ℕ^(Σ*))`: for `θ(s) = a • s`, `f₀ = 0` and `f₁ = δ_∅` are both fixed points
at distance `1`. -/
theorem lem_contractive_counterexample :
    ∃ (A : PKAAutomaton (Fin 1) (Fin 1)) (f₀ f₁ : Fin 1 → SignedMultisetMeasure (Fin 1)),
      dist f₀ f₁ = 1 ∧ dist (A.tau f₀) (A.tau f₁) = 1 ∧
      ¬ (dist (A.tau f₀) (A.tau f₁) ≤ (1 / 2 : ℝ) * dist f₀ f₁) := by
  classical
  let A : PKAAutomaton (Fin 1) (Fin 1) :=
    { step := fun _ ↦ MvPolynomial.X (some (0, 0))
      coeff_nonneg := fun _ m ↦ by
        rw [MvPolynomial.coeff_X]
        split_ifs <;> norm_num
      eval_one := fun _ ↦ by simp }
  let f₀ : Fin 1 → SignedMultisetMeasure (Fin 1) := fun _ ↦ 0
  let f₁ : Fin 1 → SignedMultisetMeasure (Fin 1) := fun _ ↦ 1
  have htau0 : A.tau f₀ = f₀ := by
    funext s
    simp [PKAAutomaton.tau, PKAAutomaton.struct, PKAAutomaton.embedStep, A, f₀]
  have htau1 : A.tau f₁ = f₁ := by
    funext s
    simp [PKAAutomaton.tau, PKAAutomaton.struct, PKAAutomaton.embedStep, A, f₁]
  have hdist01 : dist (f₀ 0) (f₁ 0) = 1 := by
    rw [dist_signed_eq]
    have hnot0 : ¬ agreeDepth (f₀ 0 - f₁ 0) 0 := by
      rw [agreeDepth_zero_iff]
      simp [f₀, f₁, SignedMultisetMeasure.toSignedMeasure_one, VectorMeasure.dirac_apply_of_mem]
    rw [ultrametricNorm_eq_pow_of_min hnot0 (fun _ hm ↦ absurd hm (Nat.not_lt_zero _)), pow_zero]
  have hdist : dist f₀ f₁ = 1 := by
    apply le_antisymm
    · rw [dist_pi_le_iff (by norm_num)]
      intro s
      exact ultrametricNorm_le_one _
    · calc (1 : ℝ) = dist (f₀ 0) (f₁ 0) := hdist01.symm
        _ ≤ dist f₀ f₁ := dist_le_pi_dist f₀ f₁ 0
  refine ⟨A, f₀, f₁, hdist, by rw [htau0, htau1, hdist], ?_⟩
  rw [htau0, htau1, hdist]
  norm_num

/-! ## `tauProb`, Contraction on `𝒟(ℕ^(Σ*))`, and Coinductive Semantics `sem` -/

namespace PKAAutomaton

variable {Γ S : Type*}

/-- The probability-measure behavioral operator `τ_𝒟 : (S → 𝒟(ℕ^(Σ*))) → (S → 𝒟(ℕ^(Σ*)))`. -/
noncomputable def tauProb (A : PKAAutomaton Γ S)
    (f : S → ProbMultisetMeasure Γ) (s : S) : ProbMultisetMeasure Γ := by
  classical
  let evalGen : Option (Γ × S) → ProbMultisetMeasure Γ := fun
    | none => ProbMultisetMeasure.dirac (Pi.single 1 1)
    | some (a, t) => (f t).wordAct (FreeMonoid.of a)
  have hsum : ∑ d ∈ (A.step s).support, (A.step s).coeff d = 1 := by
    have h := A.eval_one s
    rw [(A.step s).as_sum, map_sum] at h
    simpa [MvPolynomial.eval_monomial, Finsupp.prod] using h
  exact ProbMultisetMeasure.finsetMix (A.step s).support (fun d ↦ (A.step s).coeff d)
    (fun d _ ↦ A.coeff_nonneg s d) hsum (fun d ↦ d.prod fun g k ↦ evalGen g ^ k)

/-- `tauProb` agrees with `tau` under `ProbMultisetMeasure.toSigned`. -/
theorem toSigned_tauProb (A : PKAAutomaton Γ S)
    (f : S → ProbMultisetMeasure Γ) (s : S) :
    (A.tauProb f s).toSigned = A.tau (fun t ↦ (f t).toSigned) s := by
  classical
  unfold tauProb tau struct embedStep
  rw [ProbMultisetMeasure.toSigned_finsetMix]
  change _ = (extendSR (fun t ↦ (f t).toSigned)).toAlgHom (MvPolynomial.rename _ (A.step s))
  conv_rhs => rw [(A.step s).as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.rename_C,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
  congr 1
  simp only [Finsupp.prod, map_prod, map_pow]
  have hprod : (∏ x ∈ d.support,
      (match x with
        | none => ProbMultisetMeasure.dirac (Pi.single 1 1)
        | some (a, t) => (f t).wordAct (FreeMonoid.of a)) ^ d x).toSigned =
      ∏ x ∈ d.support,
      ((match x with
        | none => ProbMultisetMeasure.dirac (Pi.single 1 1)
        | some (a, t) => (f t).wordAct (FreeMonoid.of a)).toSigned) ^ d x := by
    rw [← ProbMultisetMeasure.toSignedMonoidHom_apply, map_prod]
    simp only [map_pow, ProbMultisetMeasure.toSignedMonoidHom_apply]
  rw [hprod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  cases x with
  | none =>
    simp [ProbMultisetMeasure.toSigned_dirac, MRAlgebra.eps]
  | some p =>
    rcases p with ⟨a, t⟩
    simp [ProbMultisetMeasure.toSigned_wordAct]

/-- **Repaired Lemma `lem:contractive` on `𝒟(ℕ^(Σ*))` (`main.tex:501-504`)**:
`tauProb` is `ContractingWith (1 / 2)` on `S → ProbMultisetMeasure Γ`. -/
theorem tauProb_contractingWith [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    ContractingWith (1 / 2 : ℝ≥0) A.tauProb := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  have hdist_f : dist (A.tauProb f) (A.tauProb g) =
      dist (A.tau (fun t ↦ (f t).toSigned)) (A.tau (fun t ↦ (g t).toSigned)) := by
    apply le_antisymm
    · rw [dist_pi_le_iff dist_nonneg]
      intro s
      rw [dist_prob_eq, toSigned_tauProb, toSigned_tauProb, ← dist_signed_eq]
      exact dist_le_pi_dist _ _ s
    · rw [dist_pi_le_iff dist_nonneg]
      intro s
      rw [dist_signed_eq, ← toSigned_tauProb, ← toSigned_tauProb, ← dist_prob_eq]
      exact dist_le_pi_dist _ _ s
  have hdist_arg : dist (fun t ↦ (f t).toSigned) (fun t ↦ (g t).toSigned) = dist f g := by
    apply le_antisymm
    · rw [dist_pi_le_iff dist_nonneg]
      intro s
      rw [dist_signed_eq, ← dist_prob_eq]
      exact dist_le_pi_dist f g s
    · rw [dist_pi_le_iff dist_nonneg]
      intro s
      rw [dist_prob_eq, ← dist_signed_eq]
      exact dist_le_pi_dist (fun t ↦ (f t).toSigned) (fun t ↦ (g t).toSigned) s
  rw [hdist_f, ← hdist_arg]
  have hmass : ∀ t : S, (f t).toSigned.toSignedMeasure Set.univ =
      (g t).toSigned.toSignedMeasure Set.univ := fun t ↦ by simp
  simpa using tau_dist_le_half_of_eq_totalMass A _ _ hmass

/-- The unique coinductive semantics `⟦-⟧ : S → 𝒟(ℕ^(Σ*))` obtained via Banach's fixed point
theorem (`eq:semantics`, `main.tex:551`). -/
noncomputable def sem [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    S → ProbMultisetMeasure Γ :=
  have : Nonempty (S → ProbMultisetMeasure Γ) := ⟨fun _ ↦ 1⟩
  A.tauProb_contractingWith.fixedPoint A.tauProb

/-- `A.sem` is a fixed point of `A.tauProb`. -/
theorem sem_isFixedPt [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    A.tauProb A.sem = A.sem := by
  have : Nonempty (S → ProbMultisetMeasure Γ) := ⟨fun _ ↦ 1⟩
  exact A.tauProb_contractingWith.fixedPoint_isFixedPt

/-- `A.sem` is the unique fixed point of `A.tauProb` in `S → 𝒟(ℕ^(Σ*))`. -/
theorem sem_unique [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    {f : S → ProbMultisetMeasure Γ} (hf : A.tauProb f = f) : f = A.sem := by
  have : Nonempty (S → ProbMultisetMeasure Γ) := ⟨fun _ ↦ 1⟩
  exact A.tauProb_contractingWith.fixedPoint_unique hf

/-- Signed-measure view `s ↦ (⟦s⟧).toSigned : S → 𝒮(ℕ^(Σ*))`. -/
noncomputable def semSigned [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) (s : S) :
    SignedMultisetMeasure Γ :=
  (A.sem s).toSigned

/-- The unique `(Σ*, ℝ)`-algebra morphism `⟦-⟧ : FS → 𝒮(ℕ^(Σ*))` extending `A.semSigned`. -/
noncomputable def semHom [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) (SignedMultisetMeasure Γ) :=
  extendSR A.semSigned

/-- Value of `A.semHom` on `w • ε`. -/
@[simp]
theorem semHom_X_inl [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) (w : FreeMonoid Γ) :
    A.semHom (MvPolynomial.X (Sum.inl w)) =
      MRAlgebra.act (R := ℝ) w (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ)) := by
  change extendSR A.semSigned (MvPolynomial.X (Sum.inl w)) = _
  simp

/-- Value of `A.semHom` on `w • s`. -/
@[simp]
theorem semHom_X_inr [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) (w : FreeMonoid Γ) (s : S) :
    A.semHom (MvPolynomial.X (Sum.inr (w, s))) = MRAlgebra.act (R := ℝ) w (A.semSigned s) := by
  simp [semHom]

/-- **`eq:semantics` (`main.tex:566, 585`)**: `⟦-⟧ ∘ θ‡ = ⟦-⟧`. -/
theorem semHom_comp_structMR [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    A.semHom.comp A.structMR = A.semHom := by
  unfold semHom structMR
  rw [← lem_prodf]
  congr 1
  funext s
  change A.tau (fun t ↦ (A.sem t).toSigned) s = (A.sem s).toSigned
  rw [← toSigned_tauProb, sem_isFixedPt]

/-- **`eq:evalisone` (`main.tex:668`)**: `eval_{ℕ^(Σ*)} ∘ ⟦-⟧ = 𝟏 : FS → ℝ`. -/
theorem evalUniv_comp_semHom [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) :
    (evalUniv Γ).comp A.semHom = oneHom Γ S := by
  apply MRAlgHom.ext
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp only [MRAlgHom.coe_toAlgHom, MRAlgHom.comp_apply]
    simp [semHom, MRAlgebra.eps]
  · simp only [MRAlgHom.coe_toAlgHom, MRAlgHom.comp_apply]
    simp [semHom, semSigned]

/-! ## Finite Tree Induction and Extended Structure Map `θ_A` (Subsection 4.1) -/

/-- Induction principle on finite trees `FiniteTree Γ` by adding boundary words one at a time. -/
theorem finiteTree_induction [Fintype Γ] {P : FiniteTree Γ → Prop}
    (hempty : P FiniteTree.empty)
    (hinsert : ∀ (T : FiniteTree Γ) (x : FreeMonoid Γ) (hx : x ∈ T.boundary),
      P T → P (T.insert x hx))
    (T : FiniteTree Γ) : P T := by
  classical
  suffices ∀ n (T : FiniteTree Γ), T.carrier.card = n → P T from this T.carrier.card T rfl
  intro n
  induction n with
  | zero =>
    intro T hcard
    have hT : T = FiniteTree.empty := by
      ext w
      simp [Finset.card_eq_zero.mp hcard]
    exact hT ▸ hempty
  | succ n ih =>
    intro T hcard
    have hne : T.carrier.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxT, hmax⟩ := Finset.exists_max_image T.carrier (fun w ↦ w.toList.length) hne
    let T' : FiniteTree Γ :=
      { carrier := T.carrier.erase x
        prefix_closed := fun {u v} hv huv ↦ by
          rw [Finset.mem_erase] at hv ⊢
          refine ⟨fun hux ↦ hv.1 ?_, T.prefix_closed hv.2 huv⟩
          have hlen_ge : v.toList.length ≤ x.toList.length := hmax v hv.2
          subst hux
          obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp huv
          have hzlen : z.toList.length = 0 := by
            have := congrArg (fun w : FreeMonoid Γ ↦ w.toList.length) hz
            rw [FreeMonoid.toList_mul, List.length_append] at this
            omega
          have hz1 : z = 1 := by
            apply FreeMonoid.toListEquiv.injective
            exact List.eq_nil_of_length_eq_zero hzlen
          simpa [hz1] using hz }
    have hxB : x ∈ T'.boundary := by
      rw [FiniteTree.mem_boundary_iff, FiniteTree.isBoundary_iff]
      refine ⟨Finset.notMem_erase x T.carrier, fun u hux hune ↦ ?_⟩
      exact Finset.mem_erase.mpr ⟨hune, T.prefix_closed hxT hux⟩
    have hcard' : T'.carrier.card = n := by
      change (T.carrier.erase x).card = n
      rw [Finset.card_erase_of_mem hxT]
      omega
    have hTeq : T'.insert x hxB = T := by
      ext w
      simp only [FiniteTree.mem_insert_iff, T', Finset.mem_erase]
      by_cases hwx : w = x
      · subst hwx; simp [hxT]
      · simp [hwx]
    rw [← hTeq]
    exact hinsert T' x hxB (ih T' hcard')

/-- Helper: `partialEvalFS B (AlgHom.id) = AlgHom.id` whenever `B` is prefix-incomparable. -/
private lemma partialEvalFS_id {Γ S : Type*} {B : Set (FreeMonoid Γ)}
    (hB : PairwisePrefixIncomparable B) :
    partialEvalFS B (AlgHom.id ℝ (FreeSRAlgebra Γ S)) = AlgHom.id ℝ (FreeSRAlgebra Γ S) := by
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp
  · by_cases hx : ∃ x ∈ B, IsWordPrefix x w
    · rcases hx with ⟨x, hxB, hpref⟩
      obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
      rw [partialEvalFS_X_inr_of_mem hB _ hxB z s]
      simp
    · have hnot : ∀ x ∈ B, ¬ IsWordPrefix x w := fun x hxB hp ↦ hx ⟨x, hxB, hp⟩
      rw [partialEvalFS_X_inr_of_not_prefix _ hnot s]
      simp

/-- Helper: `partialEvalFS` preserves pointwise fixing of `Σ* · ε`. -/
private lemma partialEvalFS_fixes_inl {Γ S : Type*} (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hh : ∀ w : FreeMonoid Γ, h (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (w : FreeMonoid Γ) :
    partialEvalFS B h (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) := by
  rw [partialEvalFS_X_inl, hh]

/-- Helper: distinct single-letter words are disjoint and pairwise prefix-incomparable. -/
private lemma of_ne_prefix_incomparable {Γ : Type*} {a b : Γ} (hab : a ≠ b) :
    Disjoint ({FreeMonoid.of a} : Set (FreeMonoid Γ)) {FreeMonoid.of b} ∧
      PairwisePrefixIncomparable ({FreeMonoid.of a} ∪ {FreeMonoid.of b} : Set (FreeMonoid Γ)) := by
  have hne : FreeMonoid.of a ≠ FreeMonoid.of b := fun h ↦ hab (FreeMonoid.of_injective h)
  refine ⟨Set.disjoint_singleton.mpr hne, ?_⟩
  rw [pairwisePrefixIncomparable_iff]
  intro u hu v hv huv
  simp only [Set.mem_union, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp huv
    have hhd := congrArg (fun w : FreeMonoid Γ ↦ w.toList.head?) hz
    simp only [FreeMonoid.toList_of_mul, FreeMonoid.toList_of, List.head?_cons,
      Option.some.injEq] at hhd
    exact hab hhd.symm
  · exfalso
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp huv
    have hhd := congrArg (fun w : FreeMonoid Γ ↦ w.toList.head?) hz
    simp only [FreeMonoid.toList_of_mul, FreeMonoid.toList_of, List.head?_cons,
      Option.some.injEq] at hhd
    exact hab hhd
  · rfl

/-- Helper: `{of a * u}` and `{of b}` are disjoint and prefix-incomparable for `a ≠ b`. -/
private lemma of_mul_ne_prefix_incomparable {Γ : Type*} {a b : Γ} (hab : a ≠ b)
    (u : FreeMonoid Γ) :
    Disjoint ({FreeMonoid.of a * u} : Set (FreeMonoid Γ)) {FreeMonoid.of b} ∧
      PairwisePrefixIncomparable
        ({FreeMonoid.of a * u} ∪ {FreeMonoid.of b} : Set (FreeMonoid Γ)) := by
  have hne : FreeMonoid.of a * u ≠ FreeMonoid.of b := by
    intro h
    have hhd := congrArg (fun w : FreeMonoid Γ ↦ w.toList.head?) h
    simp only [FreeMonoid.toList_of_mul, FreeMonoid.toList_of, List.head?_cons,
      Option.some.injEq] at hhd
    exact hab hhd
  refine ⟨Set.disjoint_singleton.mpr hne, ?_⟩
  rw [pairwisePrefixIncomparable_iff]
  intro x hx y hy hxy
  simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp hxy
    have hhd := congrArg (fun w : FreeMonoid Γ ↦ w.toList.head?) hz
    simp only [mul_assoc, FreeMonoid.toList_of_mul, FreeMonoid.toList_of, List.head?_cons,
      Option.some.injEq] at hhd
    exact hab hhd.symm
  · exfalso
    obtain ⟨z, hz⟩ := isWordPrefix_iff_exists_mul.mp hxy
    have hhd := congrArg (fun w : FreeMonoid Γ ↦ w.toList.head?) hz
    simp only [FreeMonoid.toList_of_mul, List.head?_cons, Option.some.injEq] at hhd
    exact hab hhd
  · rfl

/-- Auxiliary recursive construction of the extended structure map `θ_B : FS →ₐ[ℝ] FS` together
with its proof that `θ_B` fixes every `w • ε` pointwise (`main.tex:589-596`). -/
private noncomputable def structTreeAux [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ) :
    { f : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S //
      ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) } := by
  classical
  exact if hB : B.carrier.Nonempty then
    let branch (a : Γ) := structTreeAux A (B.subTree a)
    let f (a : Γ) : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
      partialEvalFS {FreeMonoid.of a} (branch a).1
    have hcomm : ((Finset.univ : Finset Γ) : Set Γ).Pairwise (Commute on f) := by
      intro a _ b _ hab
      change (f a).comp (f b) = (f b).comp (f a)
      have ⟨hdisj, hinc⟩ := of_ne_prefix_incomparable hab
      exact partialEvalFS_comm (branch a).1 (branch b).1 (branch a).2 (branch b).2 hdisj hinc
    let prodMap : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
      Finset.univ.noncommProd f hcomm
    have hprod_inl : ∀ w : FreeMonoid Γ,
        prodMap (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) := by
      classical
      have hgen : ∀ (F : Finset Γ) (hc : (F : Set Γ).Pairwise (Commute on f)) (w : FreeMonoid Γ),
          (F.noncommProd f hc) (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro hc w; simp [Finset.noncommProd_empty]
        | insert a F ha ih =>
          intro hc w
          rw [Finset.noncommProd_insert_of_notMem F a f hc ha]
          change (f a) ((F.noncommProd f _) (MvPolynomial.X (Sum.inl w))) = _
          rw [ih _ w]
          exact partialEvalFS_fixes_inl {FreeMonoid.of a} (branch a).1 (branch a).2 w
      exact hgen Finset.univ hcomm
    ⟨prodMap.comp A.structHom, fun w ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, A.structHom_X_inl, hprod_inl]⟩
  else
    ⟨AlgHom.id ℝ (FreeSRAlgebra Γ S), fun _ ↦ rfl⟩
termination_by B.carrier.card
decreasing_by exact FiniteTree.card_subTree_lt hB a

/-- The extended structure map `θ_B : FS →ₐ[ℝ] FS` for a finite tree `B` (`main.tex:589-596`). -/
noncomputable def structTree [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ) :
    FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
  (structTreeAux A B).1

/-- `A.structTree B` fixes every generator `w • ε` pointwise. -/
@[simp]
theorem structTree_X_inl [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ)
    (w : FreeMonoid Γ) :
    A.structTree B (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) :=
  (structTreeAux A B).2 w

/-- Base equation: `θ_∅ = id` (`main.tex:591`). -/
@[simp]
theorem structTree_empty [Fintype Γ] (A : PKAAutomaton Γ S) :
    A.structTree FiniteTree.empty = AlgHom.id ℝ (FreeSRAlgebra Γ S) := by
  have hne : ¬ (FiniteTree.empty : FiniteTree Γ).carrier.Nonempty := by simp
  change (structTreeAux A FiniteTree.empty).1 = _
  rw [structTreeAux]
  simp only [hne, ↓reduceDIte]

/-- Tree-insertion equation: for `x ∈ ∂B`, `θ_{B ∪ {x}} = (x • θ) ∘ θ_B` (`main.tex:591`). -/
theorem structTree_insert [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ)
    {x : FreeMonoid Γ} (hx : x ∈ B.boundary) :
    A.structTree (B.insert x hx) = (partialEvalFS {x} A.structHom).comp (A.structTree B) := by
  classical
  suffices ∀ n (B : FiniteTree Γ) (x : FreeMonoid Γ) (hx : x ∈ B.boundary),
      B.carrier.card = n →
      A.structTree (B.insert x hx) = (partialEvalFS {x} A.structHom).comp (A.structTree B) from
    this B.carrier.card B x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B x hx hcard
    by_cases hB : B.carrier.Nonempty
    · have h1B : (1 : FreeMonoid Γ) ∈ B.carrier := by
        obtain ⟨w, hw⟩ := hB
        exact B.prefix_closed hw (one_isWordPrefix w)
      have hx_ne : x ≠ 1 :=
        fun h1 ↦ ((FiniteTree.isBoundary_iff B x).mp ((B.mem_boundary_iff x).mp hx)).1 (h1 ▸ h1B)
      have hx_list_ne : x.toList ≠ [] := fun hnil ↦
        hx_ne (FreeMonoid.toListEquiv.injective hnil)
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hx_list_ne
      let u : FreeMonoid Γ := FreeMonoid.ofList l
      have hxu : x = FreeMonoid.of a * u := by
        apply FreeMonoid.toListEquiv.injective
        change x.toList = (FreeMonoid.of a * u).toList
        simp [u, hal]
      subst hxu
      have hB' : (B.insert (FreeMonoid.of a * u) hx).carrier.Nonempty :=
        ⟨FreeMonoid.of a * u, by simp⟩
      have hu_bdy : u ∈ (B.subTree a).boundary := by
        rw [FiniteTree.mem_boundary_iff, FiniteTree.isBoundary_iff] at hx ⊢
        refine ⟨by simpa using hx.1, fun z hzu hzne ↦ ?_⟩
        rw [FiniteTree.mem_subTree_iff]
        exact hx.2 (FreeMonoid.of a * z)
          ((isWordPrefix_mul_left_iff (FreeMonoid.of a) z u).mpr hzu)
          (fun h ↦ hzne (freeMonoid_mul_left_cancel h))
      have hsub_eq :
          (B.insert (FreeMonoid.of a * u) hx).subTree a = (B.subTree a).insert u hu_bdy :=
        FiniteTree.subTree_insert_eq a hx
      have hsub_ne : ∀ b : Γ, b ≠ a →
          (B.insert (FreeMonoid.of a * u) hx).subTree b = B.subTree b :=
        fun b hba ↦ FiniteTree.subTree_insert_ne hba hx
      have hih : A.structTree ((B.subTree a).insert u hu_bdy) =
          (partialEvalFS {u} A.structHom).comp (A.structTree (B.subTree a)) :=
        ih (B.subTree a).carrier.card (hcard ▸ FiniteTree.card_subTree_lt hB a)
          (B.subTree a) u hu_bdy rfl
      let f₁ (c : Γ) : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
        partialEvalFS {FreeMonoid.of c}
          (A.structTree ((B.insert (FreeMonoid.of a * u) hx).subTree c))
      let f₂ (c : Γ) : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
        partialEvalFS {FreeMonoid.of c} (A.structTree (B.subTree c))
      have hc₁ : ((Finset.univ : Finset Γ) : Set Γ).Pairwise (Commute on f₁) := by
        intro c _ d _ hcd
        change (f₁ c).comp (f₁ d) = (f₁ d).comp (f₁ c)
        have ⟨hdisj, hinc⟩ := of_ne_prefix_incomparable hcd
        exact partialEvalFS_comm _ _ (A.structTree_X_inl _) (A.structTree_X_inl _) hdisj hinc
      have hc₂ : ((Finset.univ : Finset Γ) : Set Γ).Pairwise (Commute on f₂) := by
        intro c _ d _ hcd
        change (f₂ c).comp (f₂ d) = (f₂ d).comp (f₂ c)
        have ⟨hdisj, hinc⟩ := of_ne_prefix_incomparable hcd
        exact partialEvalFS_comm _ _ (A.structTree_X_inl _) (A.structTree_X_inl _) hdisj hinc
      have hunf₁ : A.structTree (B.insert (FreeMonoid.of a * u) hx) =
          (Finset.univ.noncommProd f₁ hc₁).comp A.structHom := by
        unfold structTree
        rw [structTreeAux]
        simp only [hB', ↓reduceDIte]
        rfl
      have hunf₂ : A.structTree B = (Finset.univ.noncommProd f₂ hc₂).comp A.structHom := by
        unfold structTree
        rw [structTreeAux]
        simp only [hB, ↓reduceDIte]
        rfl
      rw [hunf₁, hunf₂, ← AlgHom.comp_assoc]
      congr 1
      have ha_eq : f₁ a = (partialEvalFS {FreeMonoid.of a * u} A.structHom).comp (f₂ a) := by
        simp only [f₁, f₂, hsub_eq, hih]
        rw [← partialEvalFS_comp_singleton (FreeMonoid.of a) (A.structTree (B.subTree a))
          (partialEvalFS {u} A.structHom) (A.structTree_X_inl _)
          (partialEvalFS_fixes_inl {u} A.structHom A.structHom_X_inl),
          ← partialEvalFS_mul_singleton]
      have hprod_eq : Finset.univ.noncommProd f₁ hc₁ =
          (partialEvalFS {FreeMonoid.of a * u} A.structHom) * (Finset.univ.noncommProd f₂ hc₂) := by
        have hmem_a : a ∈ (Finset.univ : Finset Γ) := Finset.mem_univ a
        have h1 : Finset.univ.noncommProd f₁ hc₁ =
            (insert a (Finset.univ.erase a)).noncommProd f₁
              (by simpa [Finset.insert_erase hmem_a] using hc₁) :=
          Finset.noncommProd_congr (Finset.insert_erase hmem_a).symm (fun _ _ ↦ rfl) _
        have h2 : Finset.univ.noncommProd f₂ hc₂ =
            (insert a (Finset.univ.erase a)).noncommProd f₂
              (by simpa [Finset.insert_erase hmem_a] using hc₂) :=
          Finset.noncommProd_congr (Finset.insert_erase hmem_a).symm (fun _ _ ↦ rfl) _
        rw [h1, h2,
          Finset.noncommProd_insert_of_notMem _ a f₁ _ (Finset.notMem_erase a Finset.univ),
          Finset.noncommProd_insert_of_notMem _ a f₂ _ (Finset.notMem_erase a Finset.univ)]
        have herase_congr :
            (Finset.univ.erase a).noncommProd f₁ (hc₁.mono (by simp)) =
            (Finset.univ.erase a).noncommProd f₂ (hc₂.mono (by simp)) :=
          Finset.noncommProd_congr rfl (fun b hb ↦ by
            simp only [f₁, f₂, hsub_ne b (Finset.mem_erase.mp hb).1]) (hc₁.mono (by simp))
        rw [herase_congr, ha_eq]
        rfl
      exact hprod_eq
    · have hB_empty : B = FiniteTree.empty := by
        ext w
        simp [Finset.not_nonempty_iff_eq_empty.mp hB]
      subst hB_empty
      have hx1 : x = 1 := by
        simpa [FiniteTree.boundary_empty] using hx
      subst hx1
      have hB' : (FiniteTree.empty.insert (1 : FreeMonoid Γ) hx).carrier.Nonempty := ⟨1, by simp⟩
      have hsub_empty : ∀ a : Γ,
          (FiniteTree.empty.insert (1 : FreeMonoid Γ) hx).subTree a = FiniteTree.empty := by
        intro a
        ext w
        simp only [FiniteTree.mem_subTree_iff, FiniteTree.mem_insert_iff,
          FiniteTree.carrier_empty, Finset.notMem_empty, or_false, iff_false]
        intro h
        have hlen := congrArg (fun z : FreeMonoid Γ ↦ z.toList.length) h
        simp at hlen
      have hc_empty : ((Finset.univ : Finset Γ) : Set Γ).Pairwise (Commute on fun a : Γ ↦
          partialEvalFS {FreeMonoid.of a}
            (A.structTree ((FiniteTree.empty.insert 1 hx).subTree a))) := by
        intro c _ d _ hcd
        change (partialEvalFS {FreeMonoid.of c} _).comp (partialEvalFS {FreeMonoid.of d} _) =
          (partialEvalFS {FreeMonoid.of d} _).comp (partialEvalFS {FreeMonoid.of c} _)
        have ⟨hdisj, hinc⟩ := of_ne_prefix_incomparable hcd
        exact partialEvalFS_comm _ _ (A.structTree_X_inl _) (A.structTree_X_inl _) hdisj hinc
      have hunf : A.structTree (FiniteTree.empty.insert 1 hx) =
          (Finset.univ.noncommProd (fun a : Γ ↦
            partialEvalFS {FreeMonoid.of a}
              (A.structTree ((FiniteTree.empty.insert 1 hx).subTree a))) hc_empty).comp
            A.structHom := by
        unfold structTree
        rw [structTreeAux]
        simp only [hB', ↓reduceDIte]
      have hprod_id : ∀ (F : Finset Γ)
          (hc : (F : Set Γ).Pairwise (Commute on fun a : Γ ↦
            partialEvalFS {FreeMonoid.of a}
              (A.structTree ((FiniteTree.empty.insert 1 hx).subTree a)))),
          F.noncommProd (fun a : Γ ↦
            partialEvalFS {FreeMonoid.of a}
              (A.structTree ((FiniteTree.empty.insert 1 hx).subTree a))) hc =
            AlgHom.id ℝ (FreeSRAlgebra Γ S) := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro hc; exact Finset.noncommProd_empty _ hc
        | insert a F ha ih =>
          intro hc
          rw [Finset.noncommProd_insert_of_notMem F a _ hc ha, ih _]
          rw [hsub_empty a, structTree_empty,
            partialEvalFS_id (pairwisePrefixIncomparable_singleton _)]
          rfl
      rw [hunf, hprod_id, structTree_empty]
      have h1 : partialEvalFS {(1 : FreeMonoid Γ)} A.structHom = A.structHom := by
        apply MvPolynomial.algHom_ext
        rintro (w | ⟨w, s⟩)
        · simp
        · have hw : w = 1 * w := (one_mul w).symm
          conv_lhs => rw [hw]
          rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton 1) _ rfl w s]
          simp
      rw [h1]
      rfl

/-- Variable support invariant for `θ_B(s)` (`main.tex:589-595`):
all `ε`-variables of `θ_B(s)` lie in `B`, and all `S`-variables lie in `∂B × S`. -/
theorem structTree_vars [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ) (s : S) :
    (∀ w : FreeMonoid Γ,
      Sum.inl w ∈ (A.structTree B (MvPolynomial.X (Sum.inr (1, s)))).vars → w ∈ B.carrier) ∧
    (∀ (w : FreeMonoid Γ) (t : S),
      Sum.inr (w, t) ∈ (A.structTree B (MvPolynomial.X (Sum.inr (1, s)))).vars →
        w ∈ B.boundary) := by
  classical
  induction B using finiteTree_induction with
  | hempty =>
    rw [structTree_empty]
    simp [FiniteTree.boundary_empty]
  | hinsert T x hx ih =>
    rw [structTree_insert A T hx, AlgHom.coe_comp, Function.comp_apply]
    have hbind : partialEvalFS {x} A.structHom (A.structTree T (MvPolynomial.X (Sum.inr (1, s)))) =
        MvPolynomial.bind₁ (fun g ↦ partialEvalFS {x} A.structHom (MvPolynomial.X g))
          (A.structTree T (MvPolynomial.X (Sum.inr (1, s)))) := by
      have : partialEvalFS {x} A.structHom =
          MvPolynomial.bind₁ (fun g ↦ partialEvalFS {x} A.structHom (MvPolynomial.X g)) := by
        apply MvPolynomial.algHom_ext
        intro g
        simp
      exact DFunLike.congr_fun this _
    rw [hbind]
    constructor
    · intro w hw
      obtain ⟨g, hg, hwg⟩ := MvPolynomial.mem_vars_bind₁ _ _ hw
      rcases g with v | ⟨v, u⟩
      · rw [partialEvalFS_X_inl, A.structHom_X_inl] at hwg
        have hvw : w = v := by simpa using hwg
        subst hvw
        exact (FiniteTree.mem_insert_iff T hx w).mpr (Or.inr (ih.1 w hg))
      · have hvB : v ∈ T.boundary := ih.2 v u hg
        by_cases hvx : v = x
        · subst hvx
          have hxv : (MvPolynomial.X (Sum.inr (v, u)) : FreeSRAlgebra Γ S) =
              MvPolynomial.X (Sum.inr (v * 1, u)) := by rw [mul_one]
          rw [hxv, partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton v) _ rfl 1 u,
            A.structHom_X_inr_one, freeSR_act_eq_rename] at hwg
          obtain ⟨g', hg', hmap⟩ := MvPolynomial.mem_vars_rename _ (A.struct u) hwg
          rcases g' with v' | ⟨v', u'⟩
          · simp only [Sum.map_inl, Sum.inl.injEq] at hmap
            have hv'1 : v' = 1 := A.struct_vars_inl u hg'
            subst hv'1
            rw [mul_one] at hmap
            subst hmap
            exact (FiniteTree.mem_insert_iff T hx v).mpr (Or.inl rfl)
          · simp at hmap
        · have hnot : ∀ z ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix z v := by
            intro z hz hp
            rw [Set.mem_singleton_iff.mp hz] at hp
            exact hvx ((pairwisePrefixIncomparable_iff.mp T.boundary_prefix_incomparable)
              x hx v hvB hp).symm
          rw [partialEvalFS_X_inr_of_not_prefix _ hnot u] at hwg
          simp at hwg
    · intro w t hw
      obtain ⟨g, hg, hwg⟩ := MvPolynomial.mem_vars_bind₁ _ _ hw
      rcases g with v | ⟨v, u⟩
      · rw [partialEvalFS_X_inl, A.structHom_X_inl] at hwg
        simp at hwg
      · have hvB : v ∈ T.boundary := ih.2 v u hg
        by_cases hvx : v = x
        · subst hvx
          have hxv : (MvPolynomial.X (Sum.inr (v, u)) : FreeSRAlgebra Γ S) =
              MvPolynomial.X (Sum.inr (v * 1, u)) := by rw [mul_one]
          rw [hxv, partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton v) _ rfl 1 u,
            A.structHom_X_inr_one, freeSR_act_eq_rename] at hwg
          obtain ⟨g', hg', hmap⟩ := MvPolynomial.mem_vars_rename _ (A.struct u) hwg
          rcases g' with v' | ⟨v', u'⟩
          · simp at hmap
          · simp only [Sum.map_inr, Prod.map_apply, id_eq, Sum.inr.injEq, Prod.mk.injEq] at hmap
            obtain ⟨a, rfl⟩ := A.struct_vars_inr u hg'
            rw [← hmap.1]
            exact (FiniteTree.mem_boundary_insert_iff T hx _).mpr (Or.inr ⟨a, rfl⟩)
        · have hnot : ∀ z ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix z v := by
            intro z hz hp
            rw [Set.mem_singleton_iff.mp hz] at hp
            exact hvx ((pairwisePrefixIncomparable_iff.mp T.boundary_prefix_incomparable)
              x hx v hvB hp).symm
          rw [partialEvalFS_X_inr_of_not_prefix _ hnot u] at hwg
          simp only [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hwg
          rw [hwg.1]
          exact (FiniteTree.mem_boundary_insert_iff T hx v).mpr (Or.inl ⟨hvB, hvx⟩)

/-- **Lemma `lem:transcomp` (`main.tex:598-602`)**:
for finite trees `B, C` and `x ∈ ∂B`, `θ_{B ∪ xC} = (x • θ_C) ∘ θ_B`. -/
theorem lem_transcomp [Fintype Γ] (A : PKAAutomaton Γ S) (B C : FiniteTree Γ)
    {x : FreeMonoid Γ} (hx : x ∈ B.boundary) :
    A.structTree (B.graft x C hx) =
      (partialEvalFS {x} (A.structTree C)).comp (A.structTree B) := by
  induction C using finiteTree_induction with
  | hempty =>
    rw [FiniteTree.graft_empty, structTree_empty,
      partialEvalFS_id (pairwisePrefixIncomparable_singleton x)]
    rfl
  | hinsert C y hy ih =>
    have hxy : x * y ∈ (B.graft x C hx).boundary :=
      (FiniteTree.mem_boundary_graft_iff B C hx (x * y)).mpr (Or.inr ⟨y, hy, rfl⟩)
    have hgraft : B.graft x (C.insert y hy) hx = (B.graft x C hx).insert (x * y) hxy := by
      rw [← FiniteTree.graft_singletonOne C hy, ← FiniteTree.graft_graft B C _ hx hy,
        FiniteTree.graft_singletonOne]
    rw [hgraft, structTree_insert A (B.graft x C hx) hxy, ih, ← AlgHom.comp_assoc,
      partialEvalFS_mul_singleton x y A.structHom,
      partialEvalFS_comp_singleton x (A.structTree C) (partialEvalFS {y} A.structHom)
        (A.structTree_X_inl C) (partialEvalFS_fixes_inl {y} A.structHom A.structHom_X_inl),
      ← structTree_insert A C hy]

/-- Single-step semantic invariance under `x • θ`. -/
private lemma semHom_comp_partialEvalFS_struct [Fintype Γ] [Fintype S]
    (A : PKAAutomaton Γ S) (x : FreeMonoid Γ) :
    A.semHom.toAlgHom.comp (partialEvalFS {x} A.structHom) = A.semHom.toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp
  · by_cases hxw : IsWordPrefix x w
    · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
      simp only [AlgHom.coe_comp, Function.comp_apply, MRAlgHom.coe_toAlgHom]
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) A.structHom rfl z s,
        A.semHom.map_act]
      have hfix := DFunLike.congr_fun A.semHom_comp_structMR (MvPolynomial.X (Sum.inr (z, s)))
      simp only [MRAlgHom.comp_apply] at hfix
      change MRAlgebra.act (R := ℝ) x (A.semHom (A.structMR (MvPolynomial.X (Sum.inr (z, s))))) = _
      rw [hfix, ← A.semHom.map_act, freeSR_act_X_inr]
    · have hnot : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := by
        intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hxw
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [partialEvalFS_X_inr_of_not_prefix A.structHom hnot s]

/-- **Lemma `lem:iteratestruct` (`main.tex:617-620`)**:
for every finite tree `B`, `⟦-⟧ ∘ θ_B = ⟦-⟧` on all of `FS`. -/
theorem lem_iteratestruct [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S) (B : FiniteTree Γ) :
    A.semHom.toAlgHom.comp (A.structTree B) = A.semHom.toAlgHom := by
  induction B using finiteTree_induction with
  | hempty =>
    rw [structTree_empty, AlgHom.comp_id]
  | hinsert T x hx ih =>
    rw [structTree_insert A T hx, ← AlgHom.comp_assoc, semHom_comp_partialEvalFS_struct A x, ih]

/-- Total-mass invariance under `θ_B`: `𝟏 ∘ θ_B = 𝟏` for every finite tree `B`. -/
theorem oneHom_comp_structTree [Fintype Γ] (A : PKAAutomaton Γ S) (B : FiniteTree Γ) :
    (oneHom Γ S).toAlgHom.comp (A.structTree B) = (oneHom Γ S).toAlgHom := by
  have hstep : ∀ x : FreeMonoid Γ,
      (oneHom Γ S).toAlgHom.comp (partialEvalFS {x} A.structHom) = (oneHom Γ S).toAlgHom := by
    intro x
    apply MvPolynomial.algHom_ext
    rintro (w | ⟨w, s⟩)
    · simp
    · by_cases hxw : IsWordPrefix x w
      · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
        simp only [AlgHom.coe_comp, Function.comp_apply, MRAlgHom.coe_toAlgHom]
        rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) A.structHom rfl z s,
          (oneHom Γ S).map_act]
        have hcomp : (oneHom Γ S).comp A.structMR = oneHom Γ S := by
          apply MRAlgHom.ext
          apply MvPolynomial.algHom_ext
          rintro (u | ⟨u, t⟩)
          · simp only [MRAlgHom.coe_toAlgHom, MRAlgHom.comp_apply]
            simp [structMR, MRAlgebra.eps]
          · simp only [MRAlgHom.coe_toAlgHom, MRAlgHom.comp_apply]
            simp [structMR, A.oneHom_struct]
        have hfix := DFunLike.congr_fun hcomp (MvPolynomial.X (Sum.inr (z, s)))
        simp only [MRAlgHom.comp_apply] at hfix
        change MRAlgebra.act (R := ℝ) x
          (oneHom Γ S (A.structMR (MvPolynomial.X (Sum.inr (z, s))))) = _
        rw [hfix, ← (oneHom Γ S).map_act, freeSR_act_X_inr]
      · have hnot : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := by
          intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hxw
        simp only [AlgHom.coe_comp, Function.comp_apply]
        rw [partialEvalFS_X_inr_of_not_prefix A.structHom hnot s]
  induction B using finiteTree_induction with
  | hempty =>
    rw [structTree_empty, AlgHom.comp_id]
  | hinsert T x hx ih =>
    rw [structTree_insert A T hx, ← AlgHom.comp_assoc, hstep x, ih]

end PKAAutomaton

end Papers.arxiv_2507_10980
