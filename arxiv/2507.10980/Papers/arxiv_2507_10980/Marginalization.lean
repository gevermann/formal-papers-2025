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

public import Mathlib.Data.Finsupp.Antidiagonal
public import Papers.arxiv_2507_10980.BehavioralEquations

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Marginalization Operators and Behavioral Equivalence Criterion

Formalizes Subsection 4.2 (`d_A^m`, `d_{A, x}^m`, Lemmas `lem:dna` and `lem:cc`) and Section 5
(Lemma `lem:Adetermined` and Theorem `thm:necandsuf`) of `arXiv:2507.10980`:
- Decomposition of `FreeSRAlgebra Γ S` via `MvPolynomial.sumAlgEquiv`, defining `dTree` (`d_A^m`)
  and `dTreeAt` (`d_{A, x}^m`) with their defining equations (`eq:ddef`, `eq:dmdef`).
- **Lemma `lem:dna`** (`main.tex:688-699`): linearity, convolution product rule, and scalar action
  for both `dTree` and `dTreeAt`.
- **Lemma `lem:cc`** (`main.tex:741-747`): tree-grafting composition
  `d_{A ∪ xB, xy}^{(x·ℓ)·m} = d_{B, y}^ℓ ∘ d_{A, x}^m`.
- **Lemma `lem:Adetermined`** (`main.tex:816-819`): `𝟏(d_A^{m(β)}(s)) = ⟦s⟧([β]_A)`.
- **Theorem `thm:necandsuf`** (`main.tex:845-852`): necessary and sufficient algebraic criterion
  for behavioral equivalence `⟦μ⟧ = ⟦ν⟧` of finite-support signed measures `μ, ν ∈ 𝒮(ℕ^S)`.
-/

open MeasureTheory

public section

namespace Papers.arxiv_2507_10980

/-! ## Polynomial Splitting of `FreeSRAlgebra Γ S` into `ℝ[Σ* · S][Σ* · ε]` -/

/-- Canonical embedding `ℝ[Σ* · S] ↪ FS = ℝ[Σ* · ε, Σ* · S]`. -/
noncomputable def embedInr (Γ S : Type*) :
    MvPolynomial (FreeMonoid Γ × S) ℝ →ₐ[ℝ] FreeSRAlgebra Γ S :=
  MvPolynomial.rename Sum.inr

/-- `embedInr` maps `X (w, s)` to `X (Sum.inr (w, s))`. -/
@[simp]
theorem embedInr_X {Γ S : Type*} (w : FreeMonoid Γ) (s : S) :
    embedInr Γ S (MvPolynomial.X (w, s)) = MvPolynomial.X (Sum.inr (w, s)) := by
  simp [embedInr]

/-- `embedInr` fixes scalar constants `C r`. -/
theorem embedInr_C {Γ S : Type*} (r : ℝ) :
    embedInr Γ S (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [embedInr]

/-- `sumAlgEquiv` sends `embedInr Γ S q` to the constant polynomial `C q`. -/
@[simp]
theorem sumAlgEquiv_embedInr {Γ S : Type*} (q : MvPolynomial (FreeMonoid Γ × S) ℝ) :
    MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) (embedInr Γ S q) =
      MvPolynomial.C q := by
  exact DFunLike.congr_fun
    (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℝ) (S₁ := FreeMonoid Γ)
      (S₂ := FreeMonoid Γ × S)) q

/-- Monomial `m(α) = ∏_{w} (w • ε)^{m(w)}` in `FreeSRAlgebra Γ S` (`eq:monommultiset`). -/
noncomputable def monomEps {Γ S : Type*} (m : FreeMonoid Γ →₀ ℕ) : FreeSRAlgebra Γ S :=
  m.prod fun w k ↦ MvPolynomial.X (Sum.inl w) ^ k

/-- Left-shift `x • m` of a word-monomial `m : Σ* →₀ ℕ` (`main.tex:745`). -/
noncomputable def monomShift {Γ : Type*} (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) :
    FreeMonoid Γ →₀ ℕ :=
  m.mapDomain (x * ·)

/-- `monomEps 0 = 1`. -/
@[simp]
theorem monomEps_zero {Γ S : Type*} : monomEps (Γ := Γ) (S := S) 0 = 1 := by
  simp [monomEps]

/-- `monomEps (Finsupp.single w k) = X (Sum.inl w) ^ k`. -/
@[simp]
theorem monomEps_single {Γ S : Type*} (w : FreeMonoid Γ) (k : ℕ) :
    monomEps (Γ := Γ) (S := S) (Finsupp.single w k) = MvPolynomial.X (Sum.inl w) ^ k := by
  simp [monomEps]

/-- `monomShift x (Finsupp.single w k) = Finsupp.single (x * w) k`. -/
@[simp]
theorem monomShift_single {Γ : Type*} (x w : FreeMonoid Γ) (k : ℕ) :
    monomShift x (Finsupp.single w k) = Finsupp.single (x * w) k := by
  simp [monomShift, Finsupp.mapDomain_single]

/-- `monomEps (m₁ + m₂) = monomEps m₁ * monomEps m₂`. -/
theorem monomEps_add {Γ S : Type*} (m₁ m₂ : FreeMonoid Γ →₀ ℕ) :
    monomEps (Γ := Γ) (S := S) (m₁ + m₂) = monomEps m₁ * monomEps m₂ := by
  classical
  unfold monomEps
  exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)

/-- `x • monomEps m = monomEps (monomShift x m)`. -/
theorem act_monomEps {Γ S : Type*} (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) :
    MRAlgebra.act (R := ℝ) x (monomEps (Γ := Γ) (S := S) m) = monomEps (monomShift x m) := by
  classical
  unfold monomEps monomShift
  rw [Finsupp.prod_mapDomain_index_inj (fun _ _ h ↦ freeMonoid_mul_left_cancel h)]
  simp only [Finsupp.prod, map_prod, map_pow, freeSR_act_X_inl]

/-- Support of `monomShift x m` is `{ x * w | w ∈ m.support }`. -/
theorem mem_support_monomShift_iff {Γ : Type*} (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ)
    (w : FreeMonoid Γ) :
    w ∈ (monomShift x m).support ↔ ∃ u ∈ m.support, x * u = w := by
  classical
  simp only [monomShift, Finsupp.mem_support_iff]
  constructor
  · intro hw
    have hmem : w ∈ (m.mapDomain (x * ·)).support := Finsupp.mem_support_iff.mpr hw
    have hsub := Finsupp.mapDomain_support (f := (x * ·)) (s := m) hmem
    rw [Finset.mem_image] at hsub
    rcases hsub with ⟨u, hu, rfl⟩
    exact ⟨u, Finsupp.mem_support_iff.mp hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hinj : Function.Injective (x * ·) := fun _ _ h ↦ freeMonoid_mul_left_cancel h
    rw [Finsupp.mapDomain_apply_of_injective hinj m u]
    exact hu

/-- `sumAlgEquiv` sends `monomEps m` to `MvPolynomial.monomial m 1`. -/
private lemma sumAlgEquiv_monomEps {Γ S : Type*} (m : FreeMonoid Γ →₀ ℕ) :
    MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
        (monomEps (Γ := Γ) (S := S) m) =
      MvPolynomial.monomial m (1 : MvPolynomial (FreeMonoid Γ × S) ℝ) := by
  classical
  unfold monomEps
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.sumAlgEquiv_X_inl]

/-- Reconstruction of any `q ∈ FreeSRAlgebra Γ S` as a sum over `ε`-monomials. -/
private lemma freeSR_eq_sum_coeff_monomEps {Γ S : Type*} (q : FreeSRAlgebra Γ S) :
    q = ∑ m ∈ (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).support,
      embedInr Γ S
        ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).coeff m) *
      monomEps m := by
  apply (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)).injective
  rw [map_sum]
  conv_lhs => rw [(MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).as_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, sumAlgEquiv_embedInr, sumAlgEquiv_monomEps, MvPolynomial.C_mul_monomial, mul_one]

/-- Coefficient extraction from a finite `monomEps`-expansion. -/
private lemma coeff_sumAlgEquiv_sum_monomEps {Γ S : Type*} [DecidableEq (FreeMonoid Γ →₀ ℕ)]
    (F : Finset (FreeMonoid Γ →₀ ℕ))
    (c : (FreeMonoid Γ →₀ ℕ) → MvPolynomial (FreeMonoid Γ × S) ℝ)
    (m : FreeMonoid Γ →₀ ℕ) :
    (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
        (∑ k ∈ F, embedInr Γ S (c k) * monomEps k)).coeff m =
      if m ∈ F then c m else 0 := by
  classical
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ F,
      ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S))
        (embedInr Γ S (c k) * monomEps k)).coeff m = if k = m then c k else 0 := by
    intro k _
    rw [map_mul, sumAlgEquiv_embedInr, sumAlgEquiv_monomEps, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    by_cases hkm : k = m <;> simp [hkm]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Double-coefficient identity for `MvPolynomial.sumAlgEquiv`. -/
private lemma sumAlgEquiv_coeff_coeff {Γ S : Type*} (q : FreeSRAlgebra Γ S)
    (m : FreeMonoid Γ →₀ ℕ) (d : (FreeMonoid Γ × S) →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).coeff m).coeff d =
      q.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, d)) := by
  classical
  let e := MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
  induction q using MvPolynomial.induction_on' with
  | monomial f r =>
    let p := Finsupp.sumFinsuppAddEquivProdFinsupp f
    have hf_split : f = p.2.mapDomain Sum.inr + p.1.mapDomain Sum.inl := by
      ext g
      rcases g with w | ⟨w, s⟩
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective p.1 w]
        have h0 : p.2.mapDomain Sum.inr (Sum.inl w) = 0 :=
          Finsupp.mapDomain_of_notMem_range p.2 (Sum.inl w) (by simp)
        rw [h0, zero_add]
        rfl
      · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective p.2 (w, s)]
        have h0 : p.1.mapDomain Sum.inl (Sum.inr (w, s)) = 0 :=
          Finsupp.mapDomain_of_notMem_range p.1 (Sum.inr (w, s)) (by simp)
        rw [h0, add_zero]
        rfl
    have hmon_eq : MvPolynomial.monomial f r =
        embedInr Γ S (MvPolynomial.monomial p.2 r) * monomEps p.1 := by
      rw [hf_split, embedInr, MvPolynomial.rename_monomial]
      have hme : monomEps (Γ := Γ) (S := S) p.1 =
          MvPolynomial.monomial (p.1.mapDomain Sum.inl) (1 : ℝ) := by
        unfold monomEps
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
      rw [hme, MvPolynomial.monomial_mul_monomial, mul_one]
    have he_mon : e (MvPolynomial.monomial f r) =
        MvPolynomial.monomial p.1 (MvPolynomial.monomial p.2 r) := by
      rw [hmon_eq, map_mul, sumAlgEquiv_embedInr, sumAlgEquiv_monomEps,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [he_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : (p.1 = m ∧ p.2 = d) ↔ f = Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, d) := by
      rw [← Prod.mk.injEq, AddEquiv.eq_symm_apply]
    by_cases h1 : p.1 = m
    · simp only [h1, ↓reduceIte, MvPolynomial.coeff_monomial]
      by_cases h2 : p.2 = d
      · have hf' := hiff.mp ⟨h1, h2⟩
        simp only [h2, hf', ↓reduceIte]
      · have hf' : f ≠ Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, d) := fun h ↦
          h2 (hiff.mpr h).2
        simp only [h2, hf', ↓reduceIte]
    · have hf' : f ≠ Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, d) := fun h ↦
        h1 (hiff.mpr h).1
      simp only [h1, hf', ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | add q₁ q₂ ih₁ ih₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]

/-- Variable-support transfer for `sumAlgEquiv`: if `m` appears with nonzero coefficient in
`sumAlgEquiv q`, then every word in `m.support` appears as `Sum.inl w ∈ q.vars`, and every
indeterminate `(w, s)` of that coefficient appears as `Sum.inr (w, s) ∈ q.vars`. -/
private lemma sumAlgEquiv_coeff_vars {Γ S : Type*} (q : FreeSRAlgebra Γ S)
    (m : FreeMonoid Γ →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).coeff m ≠ 0 →
      ∀ w ∈ m.support, Sum.inl w ∈ q.vars) ∧
    (∀ (w : FreeMonoid Γ) (s : S),
      (w, s) ∈ ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).coeff m).vars →
        Sum.inr (w, s) ∈ q.vars) := by
  classical
  let e := MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
  constructor
  · intro hne w hw
    have hex : ∃ d : (FreeMonoid Γ × S) →₀ ℕ, ((e q).coeff m).coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (MvPolynomial.ext _ _ fun d ↦ by
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        exact hall d)
    obtain ⟨d, hd⟩ := hex
    rw [sumAlgEquiv_coeff_coeff] at hd
    by_contra hnot
    have hz := MvPolynomial.mem_support_notMem_vars_zero (MvPolynomial.mem_support_iff.mpr hd) hnot
    have hm0 : m w = 0 := by
      simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using hz
    exact Finsupp.mem_support_iff.mp hw hm0
  · intro w s hws
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hws
    obtain ⟨d, hd_supp, hws_d⟩ := hws
    have hd_ne : q.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (m, d)) ≠ 0 := by
      rw [← sumAlgEquiv_coeff_coeff]
      exact hd_supp
    by_contra hnot
    have hz := MvPolynomial.mem_support_notMem_vars_zero
      (MvPolynomial.mem_support_iff.mpr hd_ne) hnot
    have hd0 : d (w, s) = 0 := by
      simpa [Finsupp.sumFinsuppAddEquivProdFinsupp] using hz
    exact Finsupp.mem_support_iff.mp hws_d hd0

/-! ## Marginalization Operators `dTree` (`d_A^m`) and `dTreeAt` (`d_{A, x}^m`) -/

namespace PKAAutomaton

variable {Γ S : Type*}

/-- Marginalization operator `d_A^m : ℝ[S] → ℝ[∂A · S]` (`eq:ddef`, `main.tex:673-677`). -/
noncomputable def dTree [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) : MvPolynomial (FreeMonoid Γ × S) ℝ :=
  (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
    (A.structTree T (embedPoly Γ S p))).coeff m

/-- Coefficient characterization of `dTree`. -/
theorem dTree_eq_coeff [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) :
    A.dTree T m p =
      (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
        (A.structTree T (embedPoly Γ S p))).coeff m := by rfl

/-- Single-leaf marginalization operator `d_{A, x}^m : ℝ[S] → ℝ[S]` (`eq:dmdef`,
`main.tex:680-685`). -/
noncomputable def dTreeAt [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) : MvPolynomial S ℝ := by
  classical
  exact MvPolynomial.aeval
    (fun g : FreeMonoid Γ × S ↦ if g.1 = x then MvPolynomial.X g.2 else (1 : MvPolynomial S ℝ))
    (A.dTree T m p)

/-- Evaluation characterization of `dTreeAt` in terms of `dTree`. -/
theorem dTreeAt_eq_aeval [Fintype Γ] [DecidableEq (FreeMonoid Γ)] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) :
    A.dTreeAt T x m p =
      MvPolynomial.aeval
        (fun g : FreeMonoid Γ × S ↦ if g.1 = x then MvPolynomial.X g.2 else (1 : MvPolynomial S ℝ))
        (A.dTree T m p) := by
  unfold dTreeAt
  refine congrArg (fun f ↦ MvPolynomial.aeval f (A.dTree T m p)) ?_
  funext g
  by_cases h : g.1 = x <;> simp [h]

/-- Variable support of `θ_T(p)` for any `p ∈ ℝ[S]`. -/
theorem structTree_embedPoly_vars [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (p : MvPolynomial S ℝ) :
    (∀ w : FreeMonoid Γ,
      Sum.inl w ∈ (A.structTree T (embedPoly Γ S p)).vars → w ∈ T.carrier) ∧
    (∀ (w : FreeMonoid Γ) (s : S),
      Sum.inr (w, s) ∈ (A.structTree T (embedPoly Γ S p)).vars → w ∈ T.boundary) := by
  have hbind : A.structTree T (embedPoly Γ S p) =
      MvPolynomial.bind₁ (fun s : S ↦ A.structTree T (MvPolynomial.X (Sum.inr (1, s)))) p := by
    have hhom : (A.structTree T).comp (embedPoly Γ S) =
        MvPolynomial.bind₁ (fun s : S ↦ A.structTree T (MvPolynomial.X (Sum.inr (1, s)))) := by
      apply MvPolynomial.algHom_ext
      intro s
      simp
    exact DFunLike.congr_fun hhom p
  rw [hbind]
  constructor
  · intro w hw
    obtain ⟨s, _, hs⟩ := MvPolynomial.mem_vars_bind₁ _ _ hw
    exact (A.structTree_vars T s).1 w hs
  · intro w t hw
    obtain ⟨s, _, hs⟩ := MvPolynomial.mem_vars_bind₁ _ _ hw
    exact (A.structTree_vars T s).2 w t hs

/-- **`eq:ddef` (`main.tex:674`)**: `θ_T(p) = ∑_m d_T^m(p) · m`. -/
theorem structTree_eq_sum_dTree [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (p : MvPolynomial S ℝ) :
    A.structTree T (embedPoly Γ S p) =
      ∑ m ∈ (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
          (A.structTree T (embedPoly Γ S p))).support,
        embedInr Γ S (A.dTree T m p) * monomEps m :=
  freeSR_eq_sum_coeff_monomEps (A.structTree T (embedPoly Γ S p))

/-- Monomial support of `dTree`: if `d_T^m(p) ≠ 0`, then `m` is supported in `T.carrier`. -/
theorem dTree_monom_support [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) (h : A.dTree T m p ≠ 0) :
    ∀ w ∈ m.support, w ∈ T.carrier := by
  intro w hw
  exact (A.structTree_embedPoly_vars T p).1 w
    ((sumAlgEquiv_coeff_vars (A.structTree T (embedPoly Γ S p)) m).1 h w hw)

/-- Variable support of `dTree`: all variables `(w, s)` of `d_T^m(p)` satisfy `w ∈ ∂T`. -/
theorem dTree_vars_boundary [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) {w : FreeMonoid Γ} {s : S}
    (h : (w, s) ∈ (A.dTree T m p).vars) : w ∈ T.boundary :=
  (A.structTree_embedPoly_vars T p).2 w s
    ((sumAlgEquiv_coeff_vars (A.structTree T (embedPoly Γ S p)) m).2 w s h)

/-- Helper: two `ℝ`-algebra homs agreeing on `p.vars` agree on `p`. -/
private lemma algHom_eq_of_eq_on_vars'' {σ R V : Type*} [CommSemiring R] [CommSemiring V]
    [Algebra R V] (f g : MvPolynomial σ R →ₐ[R] V) {p : MvPolynomial σ R}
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

/-- **`eq:dmdef` (`main.tex:682`)**:
for `x ∈ ∂T`, `((∂T \ {x}) • 𝟏_fix)(d_T^m(p)) = x • d_{T, x}^m(p)`. -/
theorem partialEvalFS_oneFix_dTree [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    {x : FreeMonoid Γ} (hx : x ∈ T.boundary) (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) :
    partialEvalFS ((T.boundary : Set (FreeMonoid Γ)) \ {x})
        (oneFixHom Γ S) (embedInr Γ S (A.dTree T m p)) =
      MRAlgebra.act (R := ℝ) x (embedPoly Γ S (A.dTreeAt T x m p)) := by
  classical
  let B : Set (FreeMonoid Γ) := (T.boundary : Set (FreeMonoid Γ)) \ {x}
  have hB : PairwisePrefixIncomparable B :=
    T.boundary_prefix_incomparable.mono Set.sdiff_subset
  let lhsHom : MvPolynomial (FreeMonoid Γ × S) ℝ →ₐ[ℝ] FreeSRAlgebra Γ S :=
    (partialEvalFS B (oneFixHom Γ S)).comp (embedInr Γ S)
  let rhsHom : MvPolynomial (FreeMonoid Γ × S) ℝ →ₐ[ℝ] FreeSRAlgebra Γ S :=
    ((MRAlgebra.act (R := ℝ) x).comp (embedPoly Γ S)).comp
      (MvPolynomial.aeval fun g : FreeMonoid Γ × S ↦
        if g.1 = x then MvPolynomial.X g.2 else (1 : MvPolynomial S ℝ))
  change lhsHom (A.dTree T m p) = rhsHom (A.dTree T m p)
  refine algHom_eq_of_eq_on_vars'' lhsHom rhsHom ?_
  rintro ⟨y, s⟩ hys
  have hyT : y ∈ T.boundary := A.dTree_vars_boundary T m p hys
  simp only [lhsHom, rhsHom, AlgHom.coe_comp, Function.comp_apply, embedInr, MvPolynomial.rename_X,
    MvPolynomial.aeval_X]
  by_cases hyx : y = x
  · subst hyx
    have hnotB : ∀ u ∈ B, ¬ IsWordPrefix u y := by
      intro u hu hp
      exact hu.2 ((pairwisePrefixIncomparable_iff.mp T.boundary_prefix_incomparable)
        u (Finset.mem_coe.mp hu.1) y hyT hp)
    rw [partialEvalFS_X_inr_of_not_prefix _ hnotB s]
    simp
  · have hyB : y ∈ B := ⟨Finset.mem_coe.mpr hyT, hyx⟩
    have hy1 : (MvPolynomial.X (Sum.inr (y, s)) : FreeSRAlgebra Γ S) =
        MvPolynomial.X (Sum.inr (y * 1, s)) := by rw [mul_one]
    rw [hy1, partialEvalFS_X_inr_of_mem hB _ hyB 1 s]
    simp [hyx]

/-- `onePoly S (d_{T, x}^m(p)) = oneHom Γ S (embedInr Γ S (d_T^m(p)))` (`main.tex:856-861`). -/
theorem onePoly_dTreeAt_eq_oneHom_dTree [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) (p : MvPolynomial S ℝ) :
    onePoly S (A.dTreeAt T x m p) = oneHom Γ S (embedInr Γ S (A.dTree T m p)) := by
  classical
  unfold dTreeAt
  change ((onePoly S).comp (MvPolynomial.aeval _)) (A.dTree T m p) =
    ((oneHom Γ S).toAlgHom.comp (embedInr Γ S)) (A.dTree T m p)
  congr 1
  apply MvPolynomial.algHom_ext
  rintro ⟨y, s⟩
  by_cases hyx : y = x <;> simp [embedInr, hyx]

/-! ## Lemma `lem:dna`: Algebraic Properties of `dTree` and `dTreeAt` (`main.tex:688-699`) -/

/-- **Lemma `lem:dna` (`main.tex:693`, linearity for `d_A^m`)**. -/
theorem lem_dna_dTree_linear [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (m : FreeMonoid Γ →₀ ℕ) (a b : ℝ) (p q : MvPolynomial S ℝ) :
    A.dTree T m (a • p + b • q) = a • A.dTree T m p + b • A.dTree T m q := by
  simp only [A.dTree_eq_coeff T, map_add, map_smul, MvPolynomial.coeff_smul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- **Lemma `lem:dna` (`main.tex:694`, product rule for `d_A^m`)**. -/
theorem lem_dna_dTree_mul [Fintype Γ] [DecidableEq (FreeMonoid Γ)] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (m : FreeMonoid Γ →₀ ℕ) (p q : MvPolynomial S ℝ) :
    A.dTree T m (p * q) =
      ∑ kl ∈ Finset.antidiagonal m, A.dTree T kl.1 p * A.dTree T kl.2 q := by
  simp only [A.dTree_eq_coeff T, map_mul, MvPolynomial.coeff_mul]

/-- **Lemma `lem:dna` (`main.tex:695`, scalar rule at `m = 0` for `d_A^m`)**. -/
theorem lem_dna_dTree_C_zero [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ) (r : ℝ) :
    A.dTree T 0 (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [A.dTree_eq_coeff T, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, MvPolynomial.sumAlgEquiv_C_inl]
  simp

/-- **Lemma `lem:dna` (`main.tex:696`, scalar rule at `m ≠ 0` for `d_A^m`)**. -/
theorem lem_dna_dTree_C_ne_zero [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    {m : FreeMonoid Γ →₀ ℕ} (hm : m ≠ 0) (r : ℝ) :
    A.dTree T m (MvPolynomial.C r) = 0 := by
  classical
  rw [A.dTree_eq_coeff T, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.coeff_C]
  simp only [hm.symm, ↓reduceIte]

/-- **Lemma `lem:dna` (`main.tex:698`, linearity for `d_{A, x}^m`)**. -/
theorem lem_dna_dTreeAt_linear [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) (a b : ℝ) (p q : MvPolynomial S ℝ) :
    A.dTreeAt T x m (a • p + b • q) = a • A.dTreeAt T x m p + b • A.dTreeAt T x m q := by
  classical
  simp only [dTreeAt, A.lem_dna_dTree_linear T, map_add, map_smul]

/-- **Lemma `lem:dna` (`main.tex:698`, product rule for `d_{A, x}^m`)**. -/
theorem lem_dna_dTreeAt_mul [Fintype Γ] [DecidableEq (FreeMonoid Γ)] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (x : FreeMonoid Γ) (m : FreeMonoid Γ →₀ ℕ) (p q : MvPolynomial S ℝ) :
    A.dTreeAt T x m (p * q) =
      ∑ kl ∈ Finset.antidiagonal m, A.dTreeAt T x kl.1 p * A.dTreeAt T x kl.2 q := by
  classical
  simp only [dTreeAt, A.lem_dna_dTree_mul T, map_sum, map_mul]

/-- **Lemma `lem:dna` (`main.tex:698`, scalar rule at `m = 0` for `d_{A, x}^m`)**. -/
theorem lem_dna_dTreeAt_C_zero [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (x : FreeMonoid Γ) (r : ℝ) :
    A.dTreeAt T x 0 (MvPolynomial.C r) = MvPolynomial.C r := by
  classical
  simp only [dTreeAt, A.lem_dna_dTree_C_zero T, MvPolynomial.aeval_C]
  rfl

/-- **Lemma `lem:dna` (`main.tex:698`, scalar rule at `m ≠ 0` for `d_{A, x}^m`)**. -/
theorem lem_dna_dTreeAt_C_ne_zero [Fintype Γ] (A : PKAAutomaton Γ S) (T : FiniteTree Γ)
    (x : FreeMonoid Γ) {m : FreeMonoid Γ →₀ ℕ} (hm : m ≠ 0) (r : ℝ) :
    A.dTreeAt T x m (MvPolynomial.C r) = 0 := by
  classical
  simp only [dTreeAt, lem_dna_dTree_C_ne_zero A T hm r, map_zero]

/-! ## Lemma `lem:cc`: Composition of Marginalizations under Tree Grafting (`main.tex:741-804`) -/

/-- Helper: `partialEvalFS (x • B) h = partialEvalFS {x} (partialEvalFS B h)`. -/
private lemma partialEvalFS_mul_set {Γ S : Type*} (x : FreeMonoid Γ) {B : Set (FreeMonoid Γ)}
    (hB : PairwisePrefixIncomparable B) (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S) :
    partialEvalFS { w | ∃ u ∈ B, w = x * u } h = partialEvalFS {x} (partialEvalFS B h) := by
  have hxB : PairwisePrefixIncomparable { w | ∃ u ∈ B, w = x * u } := by
    have hmul := (pairwisePrefixIncomparable_singleton x).mul hB
    convert hmul using 1
    ext w
    simp
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp
  · by_cases hx : IsWordPrefix x w
    · obtain ⟨w', rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) _ rfl w' s]
      by_cases hu : ∃ u ∈ B, IsWordPrefix u w'
      · rcases hu with ⟨u, huB, hpref⟩
        obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
        rw [partialEvalFS_X_inr_of_mem hB h huB z s, ← mul_assoc,
          partialEvalFS_X_inr_of_mem hxB h ⟨u, huB, rfl⟩ z s, map_mul]
        rfl
      · have hnotB : ∀ u ∈ B, ¬ IsWordPrefix u w' := fun u huB hp ↦ hu ⟨u, huB, hp⟩
        have hnotxB : ∀ v ∈ { w | ∃ u ∈ B, w = x * u }, ¬ IsWordPrefix v (x * w') := by
          rintro _ ⟨u, huB, rfl⟩ hp
          exact hnotB u huB ((isWordPrefix_mul_left_iff x u w').mp hp)
        rw [partialEvalFS_X_inr_of_not_prefix h hnotB s,
          partialEvalFS_X_inr_of_not_prefix h hnotxB s, freeSR_act_X_inr]
    · have hnotx : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := by
        intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hx
      have hnotxB : ∀ v ∈ { w | ∃ u ∈ B, w = x * u }, ¬ IsWordPrefix v w := by
        rintro _ ⟨u, _, rfl⟩ hp
        exact hx (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨u, rfl⟩) hp)
      rw [partialEvalFS_X_inr_of_not_prefix h hnotxB s,
        partialEvalFS_X_inr_of_not_prefix _ hnotx s]

/-- Helper: `partialEvalFS {x} f` acts on `x • q` as `x • f q` when `f` fixes `Σ* · ε` pointwise. -/
private lemma partialEvalFS_singleton_act {Γ S : Type*} (x : FreeMonoid Γ)
    (f : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hf : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (q : FreeSRAlgebra Γ S) :
    partialEvalFS {x} f (MRAlgebra.act (R := ℝ) x q) = MRAlgebra.act (R := ℝ) x (f q) := by
  change ((partialEvalFS {x} f).comp (MRAlgebra.act (R := ℝ) x)) q =
    ((MRAlgebra.act (R := ℝ) x).comp f) q
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · simp [hf]
  · simp only [AlgHom.coe_comp, Function.comp_apply, freeSR_act_X_inr]
    exact partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) f rfl w s

/-- Helper: `partialEvalFS B h` fixes `monomEps m` when `h` fixes `Σ* · ε` pointwise. -/
private lemma partialEvalFS_monomEps {Γ S : Type*} (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hh : ∀ w : FreeMonoid Γ, h (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (m : FreeMonoid Γ →₀ ℕ) :
    partialEvalFS B h (monomEps m) = monomEps m := by
  unfold monomEps
  simp only [Finsupp.prod, map_prod, map_pow, partialEvalFS_X_inl, hh]

/-- **Lemma `lem:cc` (`main.tex:741-747`)**:
for finite trees `T, U`, boundary words `x ∈ ∂T`, `y ∈ ∂U`, monomials `m` supported in `T` and
`ℓ` supported in `U`, and any `p ∈ ℝ[S]`,
`d_{T ∪ xU, xy}^{(x·ℓ) + m}(p) = d_{U, y}^ℓ(d_{T, x}^m(p))`. -/
theorem lem_cc [Fintype Γ] (A : PKAAutomaton Γ S) (T U : FiniteTree Γ)
    {x y : FreeMonoid Γ} (hx : x ∈ T.boundary) (hy : y ∈ U.boundary)
    {m ℓ : FreeMonoid Γ →₀ ℕ}
    (hm : ∀ w ∈ m.support, w ∈ T.carrier) (hℓ : ∀ w ∈ ℓ.support, w ∈ U.carrier)
    (p : MvPolynomial S ℝ) :
    A.dTreeAt (T.graft x U hx) (x * y) (monomShift x ℓ + m) p =
      A.dTreeAt U y ℓ (A.dTreeAt T x m p) := by
  classical
  have hxy : x * y ∈ (T.graft x U hx).boundary :=
    (FiniteTree.mem_boundary_graft_iff T U hx (x * y)).mpr (Or.inr ⟨y, hy, rfl⟩)
  let B_TU : Set (FreeMonoid Γ) := ((T.graft x U hx).boundary : Set (FreeMonoid Γ)) \ {x * y}
  let B_T : Set (FreeMonoid Γ) := (T.boundary : Set (FreeMonoid Γ)) \ {x}
  let B_U : Set (FreeMonoid Γ) := (U.boundary : Set (FreeMonoid Γ)) \ {y}
  let xB_U : Set (FreeMonoid Γ) := { w | ∃ u ∈ B_U, w = x * u }
  have hB_U_inc : PairwisePrefixIncomparable B_U :=
    U.boundary_prefix_incomparable.mono Set.sdiff_subset
  have hset_eq : B_TU = xB_U ∪ B_T := by
    ext w
    simp only [B_TU, xB_U, B_T, B_U, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Finset.mem_coe, FiniteTree.mem_boundary_graft_iff]
    constructor
    · rintro ⟨⟨hwT, hwx⟩ | ⟨u, huU, rfl⟩, hwne⟩
      · exact Or.inr ⟨hwT, hwx⟩
      · exact Or.inl ⟨u, ⟨huU, fun huy ↦ hwne (congrArg (x * ·) huy)⟩, rfl⟩
    · rintro (⟨u, ⟨huU, huy⟩, rfl⟩ | ⟨hwT, hwx⟩)
      · exact ⟨Or.inr ⟨u, huU, rfl⟩, fun h ↦ huy (freeMonoid_mul_left_cancel h)⟩
      · refine ⟨Or.inl ⟨hwT, hwx⟩, ?_⟩
        intro h
        subst h
        have hpref : IsWordPrefix x (x * y) := isWordPrefix_iff_exists_mul.mpr ⟨y, rfl⟩
        exact hwx ((pairwisePrefixIncomparable_iff.mp T.boundary_prefix_incomparable)
          x hx (x * y) hwT hpref).symm
  have hdisj_xBU_BT : Disjoint xB_U B_T := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, _, rfl⟩ ⟨hwT, hwx⟩
    have hpref : IsWordPrefix x (x * u) := isWordPrefix_iff_exists_mul.mpr ⟨u, rfl⟩
    exact hwx ((pairwisePrefixIncomparable_iff.mp T.boundary_prefix_incomparable)
      x hx (x * u) (Finset.mem_coe.mp hwT) hpref).symm
  have hinc_union : PairwisePrefixIncomparable (xB_U ∪ B_T) := by
    rw [← hset_eq]
    exact (T.graft x U hx).boundary_prefix_incomparable.mono Set.sdiff_subset
  have hdisj_BT_x : Disjoint B_T {x} := by
    rw [Set.disjoint_singleton_right]
    simp [B_T]
  have hinc_BT_x : PairwisePrefixIncomparable (B_T ∪ {x}) :=
    T.boundary_prefix_incomparable.mono fun u hu ↦ by
      rcases hu with huBT | rfl
      · exact huBT.1
      · exact Finset.mem_coe.mpr hx
  -- Step 1: operator identity `eq:plain` (`main.tex:757-760`)
  have hplain :
      (partialEvalFS B_TU (oneFixHom Γ S)).comp (A.structTree (T.graft x U hx)) =
        (partialEvalFS {x} (partialEvalFS B_U (oneFixHom Γ S))).comp
          ((partialEvalFS {x} (A.structTree U)).comp
            ((partialEvalFS B_T (oneFixHom Γ S)).comp (A.structTree T))) := by
    rw [hset_eq, ← partialEvalFS_union (oneFixHom Γ S) (oneFixHom_X_inl (Γ := Γ) (S := S))
        hdisj_xBU_BT hinc_union,
      partialEvalFS_mul_set x hB_U_inc (oneFixHom Γ S),
      A.lem_transcomp T U hx, AlgHom.comp_assoc]
    congr 1
    rw [← AlgHom.comp_assoc (partialEvalFS B_T (oneFixHom Γ S)),
      partialEvalFS_comm (oneFixHom Γ S) (A.structTree U) (oneFixHom_X_inl (Γ := Γ) (S := S))
        (A.structTree_X_inl U) hdisj_BT_x hinc_BT_x,
      AlgHom.comp_assoc]
  -- Step 2: expand LHS (`eq:plainA`)
  have hlhs_val :
      ((partialEvalFS B_TU (oneFixHom Γ S)).comp (A.structTree (T.graft x U hx)))
          (embedPoly Γ S p) =
        ∑ k ∈ (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
            (A.structTree (T.graft x U hx) (embedPoly Γ S p))).support,
          embedInr Γ S
            (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
              (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                (A.dTreeAt (T.graft x U hx) (x * y) k p))) *
            monomEps k := by
    simp only [AlgHom.coe_comp, Function.comp_apply]
    conv_lhs => rw [A.structTree_eq_sum_dTree (T.graft x U hx) p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, A.partialEvalFS_oneFix_dTree (T.graft x U hx) hxy k p,
      partialEvalFS_monomEps B_TU (oneFixHom Γ S) (oneFixHom_X_inl (Γ := Γ) (S := S)) k]
    congr 1
    rw [freeSR_act_eq_rename]
    have hren : MvPolynomial.rename (Sum.map ((x * y) * ·) (Prod.map ((x * y) * ·) id))
        (embedPoly Γ S (A.dTreeAt (T.graft x U hx) (x * y) k p)) =
        embedInr Γ S (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
          (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
            (A.dTreeAt (T.graft x U hx) (x * y) k p))) := by
      change (MvPolynomial.rename _).comp (embedPoly Γ S) _ =
        ((embedInr Γ S).comp ((MvPolynomial.rename _).comp (MvPolynomial.rename _))) _
      congr 1
      apply MvPolynomial.algHom_ext
      intro s
      simp [embedInr]
    exact hren
  -- Step 3: expand RHS (`eq:plainB`)
  let suppT := (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
      (A.structTree T (embedPoly Γ S p))).support
  let suppU (m' : FreeMonoid Γ →₀ ℕ) :=
    (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
      (A.structTree U (embedPoly Γ S (A.dTreeAt T x m' p)))).support
  have hrhs_step1 :
      ((partialEvalFS B_T (oneFixHom Γ S)).comp (A.structTree T)) (embedPoly Γ S p) =
        ∑ m' ∈ suppT, MRAlgebra.act (R := ℝ) x (embedPoly Γ S (A.dTreeAt T x m' p)) *
          monomEps m' := by
    simp only [AlgHom.coe_comp, Function.comp_apply]
    conv_lhs => rw [A.structTree_eq_sum_dTree T p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [map_mul, A.partialEvalFS_oneFix_dTree T hx m' p,
      partialEvalFS_monomEps B_T (oneFixHom Γ S) (oneFixHom_X_inl (Γ := Γ) (S := S)) m']
  have hrhs_step2 :
      (partialEvalFS {x} (A.structTree U))
          (((partialEvalFS B_T (oneFixHom Γ S)).comp (A.structTree T)) (embedPoly Γ S p)) =
        ∑ m' ∈ suppT, ∑ ℓ' ∈ suppU m',
          MRAlgebra.act (R := ℝ) x (embedInr Γ S (A.dTree U ℓ' (A.dTreeAt T x m' p))) *
            monomEps (monomShift x ℓ' + m') := by
    rw [hrhs_step1, map_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [map_mul, partialEvalFS_singleton_act x (A.structTree U) (A.structTree_X_inl U),
      partialEvalFS_monomEps {x} (A.structTree U) (A.structTree_X_inl U) m']
    conv_lhs => rw [A.structTree_eq_sum_dTree U (A.dTreeAt T x m' p)]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [map_mul, act_monomEps, mul_assoc, ← monomEps_add]
  have hrhs_val :
      ((partialEvalFS {x} (partialEvalFS B_U (oneFixHom Γ S))).comp
          ((partialEvalFS {x} (A.structTree U)).comp
            ((partialEvalFS B_T (oneFixHom Γ S)).comp (A.structTree T))))
          (embedPoly Γ S p) =
        ∑ m' ∈ suppT, ∑ ℓ' ∈ suppU m',
          embedInr Γ S
            (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
              (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) *
            monomEps (monomShift x ℓ' + m') := by
    change (partialEvalFS {x} (partialEvalFS B_U (oneFixHom Γ S)))
      ((partialEvalFS {x} (A.structTree U))
        (((partialEvalFS B_T (oneFixHom Γ S)).comp (A.structTree T)) (embedPoly Γ S p))) = _
    rw [hrhs_step2, map_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    have hfix_BU : ∀ w : FreeMonoid Γ,
        partialEvalFS B_U (oneFixHom Γ S) (MvPolynomial.X (Sum.inl w)) =
          MvPolynomial.X (Sum.inl w) := fun w ↦ by simp
    rw [map_mul, partialEvalFS_singleton_act x _ hfix_BU,
      A.partialEvalFS_oneFix_dTree U hy ℓ' (A.dTreeAt T x m' p),
      partialEvalFS_monomEps {x} _ hfix_BU]
    congr 1
    have hact_mul : MRAlgebra.act (R := ℝ) x
        (MRAlgebra.act (R := ℝ) y (embedPoly Γ S (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) =
        MRAlgebra.act (R := ℝ) (x * y) (embedPoly Γ S (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p))) := by
      rw [map_mul]
      rfl
    rw [hact_mul, freeSR_act_eq_rename]
    have hren : MvPolynomial.rename (Sum.map ((x * y) * ·) (Prod.map ((x * y) * ·) id))
        (embedPoly Γ S (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p))) =
        embedInr Γ S (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
          (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
            (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) := by
      change (MvPolynomial.rename _).comp (embedPoly Γ S) _ =
        ((embedInr Γ S).comp ((MvPolynomial.rename _).comp (MvPolynomial.rename _))) _
      congr 1
      apply MvPolynomial.algHom_ext
      intro s
      simp [embedInr]
    exact hren
  -- Step 4: extract the coefficient of `monomShift x ℓ + m` on both sides
  have heq_p := DFunLike.congr_fun hplain (embedPoly Γ S p)
  rw [hlhs_val, hrhs_val] at heq_p
  let target : FreeMonoid Γ →₀ ℕ := monomShift x ℓ + m
  have hcoeff := congrArg
    (fun q ↦ (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S) q).coeff target) heq_p
  -- Disjointness of `T.carrier` and `x • U.carrier` gives unique factorization of `target`
  have hdisj_carriers : ∀ u w : FreeMonoid Γ, w ∈ T.carrier → x * u ≠ w := by
    intro u w hw h
    have hxT : x ∈ T.carrier :=
      T.prefix_closed hw (h ▸ isWordPrefix_iff_exists_mul.mpr ⟨u, rfl⟩)
    exact ((FiniteTree.isBoundary_iff T x).mp ((T.mem_boundary_iff x).mp hx)).1 hxT
  have huniq_fact : ∀ m' ℓ' : FreeMonoid Γ →₀ ℕ,
      (∀ w ∈ m'.support, w ∈ T.carrier) →
      (∀ w ∈ ℓ'.support, w ∈ U.carrier) →
      monomShift x ℓ' + m' = target → m' = m ∧ ℓ' = ℓ := by
    intro m' ℓ' hm' hℓ' heq
    have hm_eq : m' = m := by
      ext w
      by_cases hwT : w ∈ T.carrier
      · have hpt := DFunLike.congr_fun heq w
        simp only [target, Finsupp.add_apply] at hpt
        have h1 : monomShift x ℓ' w = 0 := by
          by_contra hne
          obtain ⟨u, _, huw⟩ := (mem_support_monomShift_iff x ℓ' w).mp
            (Finsupp.mem_support_iff.mpr hne)
          exact hdisj_carriers u w hwT huw
        have h2 : monomShift x ℓ w = 0 := by
          by_contra hne
          obtain ⟨u, _, huw⟩ := (mem_support_monomShift_iff x ℓ w).mp
            (Finsupp.mem_support_iff.mpr hne)
          exact hdisj_carriers u w hwT huw
        linarith
      · have h1 : m' w = 0 := by
          by_contra hne
          exact hwT (hm' w (Finsupp.mem_support_iff.mpr hne))
        have h2 : m w = 0 := by
          by_contra hne
          exact hwT (hm w (Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    subst hm_eq
    have hshift_eq : monomShift x ℓ' = monomShift x ℓ := add_right_cancel heq
    refine ⟨rfl, ?_⟩
    ext u
    have hpt := DFunLike.congr_fun hshift_eq (x * u)
    have hinj : Function.Injective (x * ·) := fun _ _ h ↦ freeMonoid_mul_left_cancel h
    simpa [monomShift, Finsupp.mapDomain_apply_of_injective hinj] using hpt
  -- Compute LHS coefficient
  have hlhs_coeff :
      (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
        (∑ k ∈ (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
            (A.structTree (T.graft x U hx) (embedPoly Γ S p))).support,
          embedInr Γ S
            (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
              (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                (A.dTreeAt (T.graft x U hx) (x * y) k p))) *
            monomEps k)).coeff target =
        MvPolynomial.rename (Prod.map ((x * y) * ·) id)
          (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
            (A.dTreeAt (T.graft x U hx) (x * y) target p)) := by
    rw [coeff_sumAlgEquiv_sum_monomEps]
    split_ifs with hmem
    · rfl
    · have hd0 : A.dTree (T.graft x U hx) target p = 0 := by
        simpa [dTree, MvPolynomial.mem_support_iff] using hmem
      simp [dTreeAt, hd0]
  -- Compute RHS coefficient
  have hrhs_coeff :
      (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
        (∑ m' ∈ suppT, ∑ ℓ' ∈ suppU m',
          embedInr Γ S
            (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
              (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) *
            monomEps (monomShift x ℓ' + m'))).coeff target =
        MvPolynomial.rename (Prod.map ((x * y) * ·) id)
          (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
            (A.dTreeAt U y ℓ (A.dTreeAt T x m p))) := by
    rw [map_sum, MvPolynomial.coeff_sum]
    have hinner : ∀ m' ∈ suppT,
        (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
          (∑ ℓ' ∈ suppU m',
            embedInr Γ S
              (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
                (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                  (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) *
              monomEps (monomShift x ℓ' + m'))).coeff target =
          if m' = m then
            MvPolynomial.rename (Prod.map ((x * y) * ·) id)
              (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                (A.dTreeAt U y ℓ (A.dTreeAt T x m p)))
          else 0 := by
      intro m' hm'
      rw [map_sum, MvPolynomial.coeff_sum]
      have hm'_supp : ∀ w ∈ m'.support, w ∈ T.carrier :=
        A.dTree_monom_support T m' p (MvPolynomial.mem_support_iff.mp hm')
      have hterm : ∀ ℓ' ∈ suppU m',
          ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S))
            (embedInr Γ S
              (MvPolynomial.rename (Prod.map ((x * y) * ·) id)
                (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                  (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))) *
              monomEps (monomShift x ℓ' + m'))).coeff target =
            if monomShift x ℓ' + m' = target then
              MvPolynomial.rename (Prod.map ((x * y) * ·) id)
                (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                  (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))
            else 0 := by
        intro ℓ' _
        rw [map_mul, sumAlgEquiv_embedInr, sumAlgEquiv_monomEps, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm'eq : m' = m
      · subst hm'eq
        simp only [↓reduceIte]
        have hsimp : ∀ ℓ' ∈ suppU m',
            (if monomShift x ℓ' + m' = target then
              MvPolynomial.rename (Prod.map ((x * y) * ·) id)
                (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                  (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))
            else 0) =
            if ℓ' = ℓ then
              MvPolynomial.rename (Prod.map ((x * y) * ·) id)
                (MvPolynomial.rename (fun s : S ↦ ((1 : FreeMonoid Γ), s))
                  (A.dTreeAt U y ℓ' (A.dTreeAt T x m' p)))
            else 0 := by
          intro ℓ' hℓ'
          have hℓ'_supp : ∀ w ∈ ℓ'.support, w ∈ U.carrier :=
            A.dTree_monom_support U ℓ' (A.dTreeAt T x m' p) (MvPolynomial.mem_support_iff.mp hℓ')
          by_cases heq' : ℓ' = ℓ
          · subst heq'; simp [target]
          · have hne' : monomShift x ℓ' + m' ≠ target := fun h ↦
              heq' (huniq_fact m' ℓ' hm'_supp hℓ'_supp h).2
            simp [heq', hne']
        rw [Finset.sum_congr rfl hsimp]
        simp only [Finset.sum_ite_eq', suppU]
        split_ifs with hmemU
        · rfl
        · have hd0 : A.dTree U ℓ (A.dTreeAt T x m' p) = 0 := by
            simpa [dTree, MvPolynomial.mem_support_iff] using hmemU
          have hat0 : A.dTreeAt U y ℓ (A.dTreeAt T x m' p) = 0 := by
            change MvPolynomial.aeval _ (A.dTree U ℓ (A.dTreeAt T x m' p)) = 0
            rw [hd0, map_zero]
          rw [hat0, map_zero, map_zero]
      · simp only [hm'eq, ↓reduceIte]
        refine Finset.sum_eq_zero fun ℓ' hℓ' ↦ ?_
        have hℓ'_supp : ∀ w ∈ ℓ'.support, w ∈ U.carrier :=
          A.dTree_monom_support U ℓ' (A.dTreeAt T x m' p) (MvPolynomial.mem_support_iff.mp hℓ')
        have hne : monomShift x ℓ' + m' ≠ target := fun h ↦
          hm'eq (huniq_fact m' ℓ' hm'_supp hℓ'_supp h).1
        simp [hne]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_ite_eq', suppT]
    split_ifs with hmemT
    · rfl
    · have hd0 : A.dTree T m p = 0 := by
        simpa [dTree, MvPolynomial.mem_support_iff] using hmemT
      have hat0 : A.dTreeAt T x m p = 0 := by
        unfold dTreeAt
        rw [hd0, map_zero]
      have hd0' : A.dTreeAt U y ℓ 0 = 0 := by
        simp [dTreeAt, dTree]
      rw [hat0, hd0', map_zero, map_zero]
  rw [hlhs_coeff, hrhs_coeff] at hcoeff
  have hinj1 : Function.Injective (MvPolynomial.rename (R := ℝ)
      (Prod.map ((x * y) * ·) (id : S → S))) := by
    refine MvPolynomial.rename_injective _ fun ⟨w₁, s₁⟩ ⟨w₂, s₂⟩ hp ↦ ?_
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hp
    exact Prod.ext (freeMonoid_mul_left_cancel hp.1) hp.2
  have hinj2 : Function.Injective (MvPolynomial.rename (R := ℝ)
      (fun s : S ↦ ((1 : FreeMonoid Γ), s))) := by
    refine MvPolynomial.rename_injective _ fun s₁ s₂ hs ↦ ?_
    simpa using hs
  exact hinj2 (hinj1 hcoeff)

/-! ## Section 5: Lemma `lem:Adetermined` and Theorem `thm:necandsuf` (`main.tex:807-868`) -/

/-- The monomial `m(α) = ∏_{w ∈ T} (w • ε)^{α(w)}` corresponding to a multiset `α : Σ* → ℕ` on a
finite tree `T` (`eq:monommultiset`, `main.tex:813`). -/
noncomputable def multisetMonom (T : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) : FreeMonoid Γ →₀ ℕ := by
  classical
  exact Finsupp.onFinset T.carrier (fun w ↦ if w ∈ T.carrier then α w else 0) (by
    intro w hw
    by_contra hnot
    simp [hnot] at hw)

/-- Support of `multisetMonom T α` is contained in `T.carrier`. -/
theorem multisetMonom_support_subset (T : FiniteTree Γ) (α : FreeMonoid Γ → ℕ) :
    ∀ w ∈ (multisetMonom T α).support, w ∈ T.carrier := by
  classical
  intro w hw
  have hne : (multisetMonom T α) w ≠ 0 := Finsupp.mem_support_iff.mp hw
  by_contra hnot
  simp [multisetMonom, hnot] at hne

/-- Evaluation of `multisetMonom T α` at `w ∈ T.carrier`. -/
@[simp]
theorem multisetMonom_apply_of_mem (T : FiniteTree Γ) (α : FreeMonoid Γ → ℕ)
    {w : FreeMonoid Γ} (hw : w ∈ T.carrier) :
    multisetMonom T α w = α w := by
  classical
  change (Finsupp.onFinset T.carrier (fun w ↦ if w ∈ T.carrier then α w else 0) _) w = _
  simp [hw]

/-- `SignedMultisetMeasure.dirac α * SignedMultisetMeasure.dirac β = dirac (α + β)`. -/
private lemma signedDirac_mul [Finite Γ] (α β : FreeMonoid Γ → ℕ) :
    SignedMultisetMeasure.dirac α * SignedMultisetMeasure.dirac β =
      SignedMultisetMeasure.dirac (α + β) := by
  cases nonempty_fintype Γ
  classical
  apply SignedMultisetMeasure.ext
  apply signedMeasure_ext_cylinderSet
  intro T γ
  rw [SignedMultisetMeasure.mul_apply_cylinderSet]
  conv_rhs => rw [SignedMultisetMeasure.toSignedMeasure_dirac]
  by_cases hmem : α + β ∈ cylinderSet T γ
  · rw [VectorMeasure.dirac_apply_of_mem (measurableSet_cylinderSet T γ) hmem]
    let δ₀ : T.carrier → ℕ := fun w ↦ α w.1
    have hδ₀_mem : δ₀ ∈ SignedMultisetMeasure.subMultisets T γ := by
      rw [SignedMultisetMeasure.mem_subMultisets_iff]
      intro w
      have hpt : α w.1 + β w.1 = γ w.1 := mem_cylinderSet_iff.mp hmem w.1 w.2
      change α w.1 ≤ γ w.1
      omega
    rw [Finset.sum_eq_single δ₀]
    · have hα_in : α ∈ cylinderSet T (SignedMultisetMeasure.extendZero T δ₀) := by
        rw [mem_cylinderSet_iff]
        intro w hw
        simp [δ₀, hw]
      have hβ_in : β ∈ cylinderSet T
          (SignedMultisetMeasure.extendZero T (fun w ↦ γ w.1 - δ₀ w)) := by
        rw [mem_cylinderSet_iff]
        intro w hw
        have hpt := mem_cylinderSet_iff.mp hmem w hw
        change α w + β w = γ w at hpt
        simp only [SignedMultisetMeasure.extendZero_apply_of_mem T _ hw, δ₀]
        omega
      rw [SignedMultisetMeasure.toSignedMeasure_dirac,
        SignedMultisetMeasure.toSignedMeasure_dirac,
        VectorMeasure.dirac_apply_of_mem (measurableSet_cylinderSet T _) hα_in,
        VectorMeasure.dirac_apply_of_mem (measurableSet_cylinderSet T _) hβ_in, mul_one]
    · intro δ _ hne
      have hα_not : α ∉ cylinderSet T (SignedMultisetMeasure.extendZero T δ) := by
        intro hα_in
        apply hne
        funext ⟨w, hw⟩
        have hpt := mem_cylinderSet_iff.mp hα_in w hw
        simpa [hw, δ₀] using hpt.symm
      rw [SignedMultisetMeasure.toSignedMeasure_dirac,
        VectorMeasure.dirac_apply_of_notMem hα_not, zero_mul]
    · intro hnot; exact absurd hδ₀_mem hnot
  · rw [VectorMeasure.dirac_apply_of_notMem hmem]
    refine Finset.sum_eq_zero fun δ hδ ↦ ?_
    by_cases hα_in : α ∈ cylinderSet T (SignedMultisetMeasure.extendZero T δ)
    · have hβ_not : β ∉ cylinderSet T
          (SignedMultisetMeasure.extendZero T (fun w ↦ γ w.1 - δ w)) := by
        intro hβ_in
        apply hmem
        rw [mem_cylinderSet_iff]
        intro w hw
        have h1 := mem_cylinderSet_iff.mp hα_in w hw
        have h2 := mem_cylinderSet_iff.mp hβ_in w hw
        have hle : δ ⟨w, hw⟩ ≤ γ w := SignedMultisetMeasure.mem_subMultisets_iff.mp hδ ⟨w, hw⟩
        simp only [SignedMultisetMeasure.extendZero_apply_of_mem T _ hw] at h1 h2
        change α w + β w = γ w
        omega
      rw [SignedMultisetMeasure.toSignedMeasure_dirac,
        SignedMultisetMeasure.toSignedMeasure_dirac,
        VectorMeasure.dirac_apply_of_notMem hβ_not, mul_zero]
    · rw [SignedMultisetMeasure.toSignedMeasure_dirac,
        VectorMeasure.dirac_apply_of_notMem hα_in, zero_mul]

/-- `SignedMultisetMeasure.dirac α ^ k = dirac (k • α)`. -/
private lemma signedDirac_pow [Finite Γ] (α : FreeMonoid Γ → ℕ) (k : ℕ) :
    SignedMultisetMeasure.dirac α ^ k = SignedMultisetMeasure.dirac (k • α) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_smul]
    apply SignedMultisetMeasure.ext
    rw [SignedMultisetMeasure.toSignedMeasure_one, SignedMultisetMeasure.toSignedMeasure_dirac]
  | succ k ih =>
    rw [pow_succ, ih, signedDirac_mul, succ_nsmul]

/-- `A.semHom (monomEps m) = SignedMultisetMeasure.dirac (fun w ↦ m w)` (`main.tex:823-827`). -/
theorem semHom_monomEps [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (m : FreeMonoid Γ →₀ ℕ) :
    A.semHom (monomEps m) = SignedMultisetMeasure.dirac (fun w ↦ m w) := by
  classical
  have hsingle : ∀ w : FreeMonoid Γ,
      A.semHom (MvPolynomial.X (Sum.inl w)) =
        SignedMultisetMeasure.dirac (Pi.single w 1 : FreeMonoid Γ → ℕ) := by
    intro w
    rw [A.semHom_X_inl w]
    change MRAlgebra.act (R := ℝ) w (SignedMultisetMeasure.dirac (Pi.single 1 1)) = _
    rw [← ProbMultisetMeasure.toSigned_dirac, ← ProbMultisetMeasure.toSigned_wordAct,
      ← ProbMultisetMeasure.toSigned_dirac]
    congr 1
    apply ProbMultisetMeasure.toSigned_injective
    apply SignedMultisetMeasure.ext
    ext E hE
    rw [ProbMultisetMeasure.toSigned_wordAct, SignedMultisetMeasure.act_apply w _ hE,
      ProbMultisetMeasure.toSigned_dirac, SignedMultisetMeasure.toSignedMeasure_dirac,
      ProbMultisetMeasure.toSigned_dirac, SignedMultisetMeasure.toSignedMeasure_dirac]
    have hws : wordShift w (Pi.single 1 1 : FreeMonoid Γ → ℕ) = Pi.single w 1 := by
      funext u
      by_cases hwu : IsWordPrefix w u
      · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hwu
        rw [wordShift_apply_mul]
        by_cases hz : z = 1
        · subst hz; simp
        · have hne : w * z ≠ w :=
            fun h ↦ hz (freeMonoid_mul_left_cancel (h.trans (mul_one w).symm))
          simp [hz, hne]
      · rw [wordShift_apply_of_not_prefix hwu]
        have hne : u ≠ w := fun h ↦ hwu (h ▸ isWordPrefix_refl w)
        simp [hne]
    by_cases hmem : (Pi.single w 1 : FreeMonoid Γ → ℕ) ∈ E
    · have hpre : (Pi.single 1 1 : FreeMonoid Γ → ℕ) ∈ wordShift w ⁻¹' E := by
        simpa [Set.mem_preimage, hws] using hmem
      rw [VectorMeasure.dirac_apply_of_mem (measurable_wordShift w hE) hpre,
        VectorMeasure.dirac_apply_of_mem hE hmem]
    · have hpre : (Pi.single 1 1 : FreeMonoid Γ → ℕ) ∉ wordShift w ⁻¹' E := by
        simpa [Set.mem_preimage, hws] using hmem
      rw [VectorMeasure.dirac_apply_of_notMem hpre, VectorMeasure.dirac_apply_of_notMem hmem]
  have hprod : ∀ (F : Finset (FreeMonoid Γ)) (g : FreeMonoid Γ → ℕ),
      (∏ w ∈ F, SignedMultisetMeasure.dirac (Pi.single w (g w) : FreeMonoid Γ → ℕ)) =
        SignedMultisetMeasure.dirac (∑ w ∈ F, (Pi.single w (g w) : FreeMonoid Γ → ℕ)) := by
    intro F g
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      apply SignedMultisetMeasure.ext
      rw [SignedMultisetMeasure.toSignedMeasure_one, SignedMultisetMeasure.toSignedMeasure_dirac]
    | insert a F ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, signedDirac_mul]
  change A.semHom.toAlgHom (monomEps m) = _
  unfold monomEps
  simp only [Finsupp.prod, map_prod, map_pow, MRAlgHom.coe_toAlgHom, hsingle, signedDirac_pow]
  have hsmul : ∀ w : FreeMonoid Γ,
      m w • (Pi.single w 1 : FreeMonoid Γ → ℕ) = Pi.single w (m w) := by
    intro w
    funext u
    by_cases hu : u = w <;> simp [hu]
  simp_rw [hsmul]
  rw [hprod]
  congr 1
  funext u
  rw [Finset.sum_apply]
  by_cases hu : u ∈ m.support
  · rw [Finset.sum_eq_single u (fun w _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd hu hnot)]
    simp
  · rw [Finset.sum_eq_zero (fun w hw ↦ by
      have hne : u ≠ w := fun h ↦ hu (h ▸ hw)
      simp [hne])]
    exact (Finsupp.notMem_support_iff.mp hu).symm

/-- Predicate: `μ` vanishes on every `T`-cylinder `[γ]_T` where `γ` is nonzero on `T`. -/
private def zeroOnTree {Γ : Type*} (T : FiniteTree Γ) (μ : SignedMultisetMeasure Γ) : Prop :=
  ∀ γ : FreeMonoid Γ → ℕ, (∃ w ∈ T.carrier, γ w ≠ 0) → μ.toSignedMeasure (cylinderSet T γ) = 0

private lemma zeroOnTree_of_boundary_act [Fintype Γ] (T : FiniteTree Γ)
    {w : FreeMonoid Γ} (hw : w ∈ T.boundary) (μ : SignedMultisetMeasure Γ) :
    zeroOnTree T (MRAlgebra.act (R := ℝ) w μ) := by
  intro γ ⟨u, huT, hγu⟩
  rw [SignedMultisetMeasure.act_apply w μ (measurableSet_cylinderSet T γ)]
  have hempty : wordShift w ⁻¹' cylinderSet T γ = ∅ := by
    ext β
    simp only [Set.mem_preimage, mem_cylinderSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    refine ⟨u, huT, ?_⟩
    have hnot_pref : ¬ IsWordPrefix w u := fun hp ↦
      ((FiniteTree.isBoundary_iff T w).mp ((T.mem_boundary_iff w).mp hw)).1 (T.prefix_closed huT hp)
    rw [wordShift_apply_of_not_prefix hnot_pref]
    exact Ne.symm hγu
  rw [hempty, VectorMeasure.empty]

private lemma zeroOnTree_one (T : FiniteTree Γ) :
    zeroOnTree T (1 : SignedMultisetMeasure Γ) := by
  intro γ ⟨u, huT, hγu⟩
  rw [SignedMultisetMeasure.toSignedMeasure_one]
  have h0 : (0 : FreeMonoid Γ → ℕ) ∉ cylinderSet T γ := by
    intro hmem
    have hpt := mem_cylinderSet_iff.mp hmem u huT
    exact hγu hpt.symm
  exact VectorMeasure.dirac_apply_of_notMem h0

private lemma zeroOnTree_add (T : FiniteTree Γ) {μ ν : SignedMultisetMeasure Γ}
    (hμ : zeroOnTree T μ) (hν : zeroOnTree T ν) : zeroOnTree T (μ + ν) := by
  intro γ hγ
  rw [SignedMultisetMeasure.toSignedMeasure_add, add_apply, hμ γ hγ, hν γ hγ, add_zero]

private lemma zeroOnTree_smul (T : FiniteTree Γ) (r : ℝ)
    {μ : SignedMultisetMeasure Γ} (hμ : zeroOnTree T μ) : zeroOnTree T (r • μ) := by
  intro γ hγ
  rw [SignedMultisetMeasure.toSignedMeasure_smul, smul_apply, hμ γ hγ, smul_zero]

private lemma zeroOnTree_mul (T : FiniteTree Γ) {μ ν : SignedMultisetMeasure Γ}
    (hμ : zeroOnTree T μ) (hν : zeroOnTree T ν) : zeroOnTree T (μ * ν) := by
  intro γ ⟨u, huT, hγu⟩
  rw [SignedMultisetMeasure.mul_apply_cylinderSet]
  refine Finset.sum_eq_zero fun δ hδ ↦ ?_
  by_cases hδu : δ ⟨u, huT⟩ = 0
  · have hsub : γ u - δ ⟨u, huT⟩ ≠ 0 := by omega
    have hν0 := hν (SignedMultisetMeasure.extendZero T (fun w ↦ γ w.1 - δ w))
      ⟨u, huT, by simp [huT, hsub]⟩
    rw [hν0, mul_zero]
  · have hμ0 := hμ (SignedMultisetMeasure.extendZero T δ) ⟨u, huT, by simp [huT, hδu]⟩
    rw [hμ0, zero_mul]

private lemma zeroOnTree_semHom_dTree [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (c : MvPolynomial (FreeMonoid Γ × S) ℝ)
    (hc : ∀ (w : FreeMonoid Γ) (s : S), (w, s) ∈ c.vars → w ∈ T.boundary) :
    zeroOnTree T (A.semHom (embedInr Γ S c)) := by
  classical
  change zeroOnTree T ((A.semHom.toAlgHom.comp (embedInr Γ S)) c)
  rw [c.as_sum, map_sum]
  have hsum : ∀ (F : Finset ((FreeMonoid Γ × S) →₀ ℕ))
      (f : ((FreeMonoid Γ × S) →₀ ℕ) → SignedMultisetMeasure Γ),
      (∀ d ∈ F, zeroOnTree T (f d)) → zeroOnTree T (∑ d ∈ F, f d) := by
    intro F f hf
    induction F using Finset.induction_on with
    | empty =>
      intro γ _
      simp [SignedMultisetMeasure.toSignedMeasure_zero]
    | insert d F hd ih =>
      rw [Finset.sum_insert hd]
      exact zeroOnTree_add T (hf d (Finset.mem_insert_self d F))
        (ih fun d' hd' ↦ hf d' (Finset.mem_insert_of_mem hd'))
  refine hsum _ _ fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    ← Algebra.smul_def]
  refine zeroOnTree_smul T _ ?_
  simp only [Finsupp.prod, map_prod, map_pow]
  have hprod : ∀ (G : Finset (FreeMonoid Γ × S))
      (g : (FreeMonoid Γ × S) → SignedMultisetMeasure Γ),
      (∀ v ∈ G, zeroOnTree T (g v)) → zeroOnTree T (∏ v ∈ G, g v) := by
    intro G g hg
    induction G using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact zeroOnTree_one T
    | insert v G hv ih =>
      rw [Finset.prod_insert hv]
      exact zeroOnTree_mul T (hg v (Finset.mem_insert_self v G))
        (ih fun v' hv' ↦ hg v' (Finset.mem_insert_of_mem hv'))
  refine hprod _ _ fun ⟨w, s⟩ hws ↦ ?_
  have hvar : (w, s) ∈ c.vars := by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hws (MvPolynomial.mem_support_notMem_vars_zero hd hnot)
  have hwB : w ∈ T.boundary := hc w s hvar
  have hbase :
      zeroOnTree T (((A.semHom.toAlgHom.comp (embedInr Γ S)) (MvPolynomial.X (w, s)))) := by
    simp only [AlgHom.coe_comp, Function.comp_apply, embedInr, MvPolynomial.rename_X,
      MRAlgHom.coe_toAlgHom, A.semHom_X_inr]
    exact zeroOnTree_of_boundary_act T hwB (A.semSigned s)
  have hpow : ∀ k : ℕ, zeroOnTree T
      (((A.semHom.toAlgHom.comp (embedInr Γ S)) (MvPolynomial.X (w, s))) ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact zeroOnTree_one T
    | succ k ih => rw [pow_succ]; exact zeroOnTree_mul T ih hbase
  exact hpow (d (w, s))

/-- If `μ` vanishes on every nonzero `T`-cylinder, then `μ([0]_T) = μ(ℕ^(Σ*))`. -/
private lemma zeroOnTree_apply_zero_eq_univ (T : FiniteTree Γ)
    {μ : SignedMultisetMeasure Γ} (hμ : zeroOnTree T μ) :
    μ.toSignedMeasure (cylinderSet T 0) = μ.toSignedMeasure Set.univ := by
  classical
  have hunion : (Set.univ : Set (FreeMonoid Γ → ℕ)) =
      ⋃ f : T.carrier → ℕ, cylinderSet T (SignedMultisetMeasure.extendZero T f) := by
    ext α
    simp only [Set.mem_univ, Set.mem_iUnion, mem_cylinderSet_iff, true_iff]
    refine ⟨fun w ↦ α w.1, fun w hw ↦ ?_⟩
    simp [hw]
  have hdisj : Pairwise (Function.onFun Disjoint fun f : T.carrier → ℕ ↦
      cylinderSet T (SignedMultisetMeasure.extendZero T f)) := by
    intro f₁ f₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro α h1 h2
    apply hne
    funext ⟨w, hw⟩
    have e1 := mem_cylinderSet_iff.mp h1 w hw
    have e2 := mem_cylinderSet_iff.mp h2 w hw
    simp only [SignedMultisetMeasure.extendZero_apply_of_mem T _ hw] at e1 e2
    exact e1.symm.trans e2
  have hmeas : ∀ f : T.carrier → ℕ,
      MeasurableSet (cylinderSet T (SignedMultisetMeasure.extendZero T f)) :=
    fun f ↦ measurableSet_cylinderSet T (SignedMultisetMeasure.extendZero T f)
  have : Countable (T.carrier → ℕ) := inferInstance
  rw [hunion, VectorMeasure.of_disjoint_iUnion hmeas hdisj]
  have htsum :
      ∑' f : T.carrier → ℕ,
          μ.toSignedMeasure (cylinderSet T (SignedMultisetMeasure.extendZero T f)) =
        μ.toSignedMeasure (cylinderSet T (SignedMultisetMeasure.extendZero T 0)) := by
    rw [tsum_eq_single (0 : T.carrier → ℕ)]
    intro f hf
    have hex : ∃ w : T.carrier, f w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (funext hall)
    obtain ⟨⟨w, hw⟩, hfw⟩ := hex
    exact hμ (SignedMultisetMeasure.extendZero T f) ⟨w, hw, by simp [hw, hfw]⟩
  rw [htsum]
  congr 1
  ext α
  simp only [mem_cylinderSet_iff]
  refine forall₂_congr fun w hw ↦ ?_
  simp [hw]

/-- **Generalized Lemma `lem:Adetermined` (`main.tex:816-843`)** for arbitrary `p ∈ ℝ[S]`:
`𝟏(d_T^{m(β)}(p)) = ⟦p⟧([β]_T)`. -/
theorem lem_Adetermined_poly [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (β : FreeMonoid Γ → ℕ) (p : MvPolynomial S ℝ) :
    oneHom Γ S (embedInr Γ S (A.dTree T (multisetMonom T β) p)) =
      (A.semHom (embedPoly Γ S p)).toSignedMeasure (cylinderSet T β) := by
  classical
  have hsem_eq : A.semHom (embedPoly Γ S p) = A.semHom (A.structTree T (embedPoly Γ S p)) :=
    (DFunLike.congr_fun (A.lem_iteratestruct T) (embedPoly Γ S p)).symm
  rw [hsem_eq]; conv_rhs => rw [A.structTree_eq_sum_dTree T p]
  change _ = (A.semHom.toAlgHom _).toSignedMeasure (cylinderSet T β)
  rw [map_sum, SignedMultisetMeasure.toSignedMeasure_sum]
  have hsum_apply : ∀ (F : Finset (FreeMonoid Γ →₀ ℕ))
      (f : (FreeMonoid Γ →₀ ℕ) → SignedMultisetMeasure Γ),
      (∑ m ∈ F, (f m).toSignedMeasure) (cylinderSet T β) =
        ∑ m ∈ F, (f m).toSignedMeasure (cylinderSet T β) := by
    intro F f; induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  let supp := (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Γ) (FreeMonoid Γ × S)
      (A.structTree T (embedPoly Γ S p))).support
  have hterm : ∀ m ∈ supp,
      (A.semHom.toAlgHom (embedInr Γ S (A.dTree T m p) * monomEps m)).toSignedMeasure
          (cylinderSet T β) =
        if m = multisetMonom T β then
          oneHom Γ S (embedInr Γ S (A.dTree T (multisetMonom T β) p))
        else 0 := by
    intro m hm
    rw [map_mul, MRAlgHom.coe_toAlgHom, A.semHom_monomEps m,
      SignedMultisetMeasure.mul_apply_cylinderSet]
    have hz : zeroOnTree T (A.semHom (embedInr Γ S (A.dTree T m p))) :=
      zeroOnTree_semHom_dTree A T (A.dTree T m p) (fun w s hws ↦ A.dTree_vars_boundary T m p hws)
    have h0_mem : (0 : T.carrier → ℕ) ∈ SignedMultisetMeasure.subMultisets T β := by
      rw [SignedMultisetMeasure.mem_subMultisets_iff]; intro _; exact Nat.zero_le _
    rw [Finset.sum_eq_single (0 : T.carrier → ℕ)]
    · have hcz : cylinderSet T (SignedMultisetMeasure.extendZero T (0 : T.carrier → ℕ)) =
          cylinderSet T 0 := by
        ext α; simp only [mem_cylinderSet_iff]; exact forall₂_congr fun w hw ↦ by simp [hw]
      have hcb : cylinderSet T
            (SignedMultisetMeasure.extendZero T (fun w ↦ β w.1 - (0 : T.carrier → ℕ) w)) =
          cylinderSet T β := by
        ext α; simp only [mem_cylinderSet_iff]; exact forall₂_congr fun w hw ↦ by simp [hw]
      rw [hcz, hcb, zeroOnTree_apply_zero_eq_univ T hz,
        SignedMultisetMeasure.toSignedMeasure_dirac]
      have hval_eval : (A.semHom (embedInr Γ S (A.dTree T m p))).toSignedMeasure Set.univ =
          oneHom Γ S (embedInr Γ S (A.dTree T m p)) := by
        simpa [MRAlgHom.comp_apply, evalUniv_apply] using
          DFunLike.congr_fun A.evalUniv_comp_semHom (embedInr Γ S (A.dTree T m p))
      rw [hval_eval]
      have hm_supp : ∀ w ∈ m.support, w ∈ T.carrier :=
        A.dTree_monom_support T m p (MvPolynomial.mem_support_iff.mp hm)
      have hmem_iff : (fun w ↦ m w) ∈ cylinderSet T β ↔ m = multisetMonom T β := by
        rw [mem_cylinderSet_iff]
        refine ⟨fun h ↦ ?_, fun h w hw ↦ h ▸ multisetMonom_apply_of_mem T β hw⟩
        ext w; by_cases hw : w ∈ T.carrier
        · rw [multisetMonom_apply_of_mem T β hw]; exact h w hw
        · have h1 : m w = 0 := by_contra fun hne ↦ hw (hm_supp w (Finsupp.mem_support_iff.mpr hne))
          have h2 : multisetMonom T β w = 0 :=
            by_contra fun hne ↦ hw (multisetMonom_support_subset T β w
              (Finsupp.mem_support_iff.mpr hne))
          rw [h1, h2]
      by_cases hmeq : m = multisetMonom T β
      · subst hmeq; simp only [↓reduceIte]
        rw [VectorMeasure.dirac_apply_of_mem (measurableSet_cylinderSet T β)
          (hmem_iff.mpr rfl), mul_one]
      · simp only [hmeq, ↓reduceIte]
        rw [VectorMeasure.dirac_apply_of_notMem (mt hmem_iff.mp hmeq), mul_zero]
    · intro δ _ hδ0
      have hex : ∃ w : T.carrier, δ w ≠ 0 :=
        by_contra fun hall ↦ by push Not at hall; exact hδ0 (funext hall)
      obtain ⟨⟨w, hw⟩, hδw⟩ := hex
      rw [hz (SignedMultisetMeasure.extendZero T δ) ⟨w, hw, by simp [hw, hδw]⟩, zero_mul]
    · intro hnot; exact absurd h0_mem hnot
  rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_ite_eq', supp]
  split_ifs with hmem
  · rfl
  · have hd0 : A.dTree T (multisetMonom T β) p = 0 := by
      simpa [dTree, MvPolynomial.mem_support_iff] using hmem
    simp [hd0]

/-- **Lemma `lem:Adetermined` (`main.tex:816-819`)**:
for every finite tree `T`, multiset `β : Σ* → ℕ`, and state `s ∈ S`,
`𝟏(d_T^{m(β)}(s)) = ⟦s⟧([β]_T)`. -/
theorem lem_Adetermined [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (T : FiniteTree Γ) (β : FreeMonoid Γ → ℕ) (s : S) :
    oneHom Γ S (embedInr Γ S (A.dTree T (multisetMonom T β) (MvPolynomial.X s))) =
      (A.semSigned s).toSignedMeasure (cylinderSet T β) := by
  have h := A.lem_Adetermined_poly T β (MvPolynomial.X s)
  rw [embedPoly_X, A.semHom_X_inr, map_one, AlgHom.one_apply] at h; exact h

/-- Semantics of a finite-support signed measure `μ ∈ 𝒮(ℕ^S)` via `φ_S^{-1}` (`main.tex:847`). -/
noncomputable def semMeasure [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (μ : FiniteSupportSignedMeasure S) : SignedMultisetMeasure Γ :=
  A.semHom (embedPoly Γ S ((FiniteSupportSignedMeasure.phiEquiv S).symm μ))

/-- Semantic expansion of `A.semMeasure μ` via `A.semHom` and `phiEquiv`. -/
theorem semMeasure_eq [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (μ : FiniteSupportSignedMeasure S) :
    A.semMeasure μ = A.semHom (embedPoly Γ S ((FiniteSupportSignedMeasure.phiEquiv S).symm μ)) :=
  by rfl

/-- `A.semMeasure` respects subtraction of finite-support signed measures. -/
theorem semMeasure_sub [Fintype Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (μ ν : FiniteSupportSignedMeasure S) :
    A.semMeasure (μ - ν) = A.semMeasure μ - A.semMeasure ν := by
  unfold semMeasure
  change A.semHom.toAlgHom _ = A.semHom.toAlgHom _ - A.semHom.toAlgHom _
  simp [map_sub]

/-- **Theorem `thm:necandsuf` (`main.tex:845-852`)**:
for a probabilistic Kleene automaton `(S, θ)` over a nonempty finite alphabet `Γ` and finite-support
signed measures `μ, ν ∈ 𝒮(ℕ^S)` with `p = φ_S^{-1}(μ - ν) ∈ ℝ[S]`, we have `⟦μ⟧ = ⟦ν⟧` if and
only if `d_{T, x}^m(p) ∈ ker 𝟏` for all finite trees `T`, all `x ∈ ∂T`, and all monomials `m`
supported in `T`. -/
theorem thm_necandsuf [Fintype Γ] [Nonempty Γ] [Fintype S] (A : PKAAutomaton Γ S)
    (μ ν : FiniteSupportSignedMeasure S) :
    A.semMeasure μ = A.semMeasure ν ↔
      ∀ (T : FiniteTree Γ) (x : FreeMonoid Γ), x ∈ T.boundary →
        ∀ (m : FreeMonoid Γ →₀ ℕ), (∀ w ∈ m.support, w ∈ T.carrier) →
          A.dTreeAt T x m ((FiniteSupportSignedMeasure.phiEquiv S).symm (μ - ν)) ∈
            RingHom.ker (onePoly S).toRingHom := by
  let p : MvPolynomial S ℝ := (FiniteSupportSignedMeasure.phiEquiv S).symm (μ - ν)
  have hdiff : A.semHom (embedPoly Γ S p) = A.semMeasure μ - A.semMeasure ν := by
    change A.semHom.toAlgHom (embedPoly Γ S p) =
      A.semHom.toAlgHom (embedPoly Γ S ((FiniteSupportSignedMeasure.phiEquiv S).symm μ)) -
      A.semHom.toAlgHom (embedPoly Γ S ((FiniteSupportSignedMeasure.phiEquiv S).symm ν))
    simp only [p, map_sub]
  constructor
  · intro heq T x _ m hm
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      A.onePoly_dTreeAt_eq_oneHom_dTree T x m p]
    have hm_eq : m = multisetMonom T (fun w ↦ m w) := by
      ext w; by_cases hw : w ∈ T.carrier
      · rw [multisetMonom_apply_of_mem T _ hw]
      · have h1 : m w = 0 := by_contra fun hne ↦ hw (hm w (Finsupp.mem_support_iff.mpr hne))
        have h2 : multisetMonom T (fun u ↦ m u) w = 0 := by_contra fun hne ↦
          hw (multisetMonom_support_subset T _ w (Finsupp.mem_support_iff.mpr hne))
        rw [h1, h2]
    rw [hm_eq, A.lem_Adetermined_poly T (fun w ↦ m w) p, hdiff, heq, sub_self,
      SignedMultisetMeasure.toSignedMeasure_zero]
    rfl
  · intro hall; apply sub_eq_zero.mp; rw [← hdiff]
    apply SignedMultisetMeasure.ext; apply signedMeasure_ext_cylinderSet; intro T β
    rw [SignedMultisetMeasure.toSignedMeasure_zero]
    obtain ⟨x, hx⟩ := T.boundary_nonempty
    have hker := hall T x hx (multisetMonom T β) (multisetMonom_support_subset T β)
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      A.onePoly_dTreeAt_eq_oneHom_dTree T x (multisetMonom T β) p,
      A.lem_Adetermined_poly T β p] at hker
    exact hker

end PKAAutomaton

/-- **Necessity of `[Nonempty Γ]` in Theorem `thm:necandsuf` (`main.tex:845-852`)**:
when `Γ` is empty (`IsEmpty Γ`), `∂{ε} = ∅`, so the quantification over `x ∈ ∂T` on `T = {ε}` is
vacuous while `T = ∅` only inspects `𝟏(p) = 0`. For `A` over `Empty` and `Bool` with
`θ(false) = 1` and `θ(true) = ε`, the `d_{T, x}^m(p) ∈ ker 𝟏` condition holds for `μ = δ_{false}`
and `ν = δ_{true}`, yet `⟦μ⟧ ≠ ⟦ν⟧`. -/
theorem thm_necandsuf_empty_counterexample :
    ∃ (A : PKAAutomaton Empty Bool) (μ ν : FiniteSupportSignedMeasure Bool),
      (∀ (T : FiniteTree Empty) (x : FreeMonoid Empty), x ∈ T.boundary →
        ∀ (m : FreeMonoid Empty →₀ ℕ), (∀ w ∈ m.support, w ∈ T.carrier) →
          A.dTreeAt T x m ((FiniteSupportSignedMeasure.phiEquiv Bool).symm (μ - ν)) ∈
            RingHom.ker (onePoly Bool).toRingHom) ∧
      A.semMeasure μ ≠ A.semMeasure ν := by
  classical
  let A : PKAAutomaton Empty Bool :=
    { step := fun b ↦ if b then MvPolynomial.X none else 1
      coeff_nonneg := fun b m ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.coeff_one,
          MvPolynomial.coeff_X] <;> split_ifs <;> norm_num
      eval_one := fun b ↦ by cases b <;> simp }
  let μ := FiniteSupportSignedMeasure.phiEquiv Bool (MvPolynomial.X false)
  let ν := FiniteSupportSignedMeasure.phiEquiv Bool (MvPolynomial.X true)
  let p : MvPolynomial Bool ℝ := MvPolynomial.X false - MvPolynomial.X true
  have hp : (FiniteSupportSignedMeasure.phiEquiv Bool).symm (μ - ν) = p := by
    rw [map_sub]; simp only [μ, ν, AlgEquiv.symm_apply_apply]; rfl
  refine ⟨A, μ, ν, ?_, ?_⟩
  · intro T x hx m hm; rw [hp]
    have h1_notMem : (1 : FreeMonoid Empty) ∉ T.carrier := fun h1 ↦
      ((FiniteTree.isBoundary_iff T x).mp ((T.mem_boundary_iff x).mp hx)).1
        (Subsingleton.elim x 1 ▸ h1)
    have hT : T = FiniteTree.empty := by ext w; simp [Subsingleton.elim w 1, h1_notMem]
    subst hT; obtain rfl : x = 1 := Subsingleton.elim x 1
    obtain rfl : m = 0 := Finsupp.ext fun w ↦ by
      by_contra hne; exact absurd (hm w (Finsupp.mem_support_iff.mpr hne)) (by simp)
    have hcomp :
        (MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Empty) (FreeMonoid Empty × Bool)).toAlgHom.comp
          (embedPoly Empty Bool) =
        (IsScalarTower.toAlgHom ℝ (MvPolynomial (FreeMonoid Empty × Bool) ℝ)
          (MvPolynomial (FreeMonoid Empty) (MvPolynomial (FreeMonoid Empty × Bool) ℝ))).comp
          (MvPolynomial.rename fun s : Bool ↦ ((1 : FreeMonoid Empty), s)) :=
      MvPolynomial.algHom_ext fun s ↦ by simp
    have hd0 : A.dTree FiniteTree.empty 0 p =
        MvPolynomial.rename (fun s : Bool ↦ ((1 : FreeMonoid Empty), s)) p := by
      rw [A.dTree_eq_coeff, A.structTree_empty, AlgHom.id_apply]
      change ((MvPolynomial.sumAlgEquiv ℝ (FreeMonoid Empty)
        (FreeMonoid Empty × Bool)).toAlgHom.comp (embedPoly Empty Bool) p).coeff 0 = _
      rw [DFunLike.congr_fun hcomp p]
      change (MvPolynomial.C (MvPolynomial.rename
        (fun s : Bool ↦ ((1 : FreeMonoid Empty), s)) p) :
        MvPolynomial (FreeMonoid Empty) (MvPolynomial (FreeMonoid Empty × Bool) ℝ)).coeff 0 = _
      simp
    have hd_empty : A.dTreeAt FiniteTree.empty 1 0 p = p := by
      rw [A.dTreeAt_eq_aeval, hd0]
      exact DFunLike.congr_fun (MvPolynomial.algHom_ext (R := ℝ) (A := MvPolynomial Bool ℝ)
        fun s ↦ by simp : ((MvPolynomial.aeval _).comp (MvPolynomial.rename _)) = AlgHom.id ℝ _) p
    rw [hd_empty, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; simp [p]
  · intro hsem; let T : FiniteTree Empty := FiniteTree.singletonOne
    have h1_mem : (1 : FreeMonoid Empty) ∈ (FiniteTree.empty : FiniteTree Empty).boundary := by
      simp [FiniteTree.boundary_empty]
    have hst : A.structTree T = A.structHom := by
      have hT_eq : (FiniteTree.empty : FiniteTree Empty).insert 1 h1_mem = T := by
        ext w; simp [T, FiniteTree.mem_insert_iff]
      rw [← hT_eq, A.structTree_insert FiniteTree.empty h1_mem, A.structTree_empty, AlgHom.comp_id]
      apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
      · simp
      · conv_lhs => rw [(one_mul w).symm]
        rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton 1) _ rfl w s]; simp
    have hval := A.lem_Adetermined_poly T 0 p
    have hdiff : A.semHom (embedPoly Empty Bool p) = A.semMeasure μ - A.semMeasure ν := by
      rw [← A.semMeasure_sub μ ν, A.semMeasure_eq, hp]
    rw [hdiff, hsem, sub_self, SignedMultisetMeasure.toSignedMeasure_zero] at hval
    have hm0 : PKAAutomaton.multisetMonom T (0 : FreeMonoid Empty → ℕ) = 0 :=
      Finsupp.ext fun w ↦ by
        rw [PKAAutomaton.multisetMonom_apply_of_mem T 0 (by simp [T, Subsingleton.elim w 1])]; rfl
    have hstruct_p : A.structTree T (embedPoly Empty Bool p) =
        1 - MvPolynomial.X (Sum.inl (1 : FreeMonoid Empty)) := by
      rw [hst]
      change A.structHom
        (embedPoly Empty Bool (MvPolynomial.X false - MvPolynomial.X true)) = _
      simp only [map_sub, embedPoly_X, PKAAutomaton.structHom_X_inr_one,
        PKAAutomaton.struct_eq_embedStep]
      dsimp [A]; simp [PKAAutomaton.embedStep_X_none]
    have hd_T : A.dTree T (PKAAutomaton.multisetMonom T 0) p = 1 := by
      rw [hm0, A.dTree_eq_coeff, hstruct_p, map_sub, map_one, MvPolynomial.sumAlgEquiv_X_inl,
        AddMonoidAlgebra.coeff_sub]
      simp [MvPolynomial.coeff_X]
    rw [hd_T] at hval; change oneHom Empty Bool (embedInr Empty Bool 1) = 0 at hval
    simp only [map_one] at hval; norm_num at hval

end Papers.arxiv_2507_10980
