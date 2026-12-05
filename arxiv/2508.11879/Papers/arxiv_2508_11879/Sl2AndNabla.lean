module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PermOrder
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# $\mathfrak{sl}_2$-Operators on Padded Polynomials and the $\nabla$ Identity

Formalizes the $\mathfrak{sl}_2$-action $(\Delta, \nabla, H)$ on $V_\lambda \le R[x; y]$,
total $x$-derivative $\sum_i \partial_{x_i}$, homogenization $\mathfrak{S}_w^\pi(x; y)$, and
Theorem `thm:nabla` (Hamaker–Pechenik–Speyer–Weigandt 2020) from Dennin (arXiv:2508.11879,
§§1, 2.4). Over general rings, `isSl2Triple_paddedOps` needs `(2 : R) ≠ 0`, and Schubert degree
dominance uses `IsDominant π`.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert hiding hOp hOp_def hOp_apply

private abbrev inlEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
private abbrev inrEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩
private lemma emb_inl_inl (v : ℕ →₀ ℕ) (i : ℕ) : v.embDomain inlEmb (Sum.inl i) = v i :=
  Finsupp.embDomain_apply_self _ v i
private lemma emb_inl_inr (v : ℕ →₀ ℕ) (i : ℕ) : v.embDomain inlEmb (Sum.inr i) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, h⟩; cases h)
private lemma emb_inr_inl (v : ℕ →₀ ℕ) (i : ℕ) : v.embDomain inrEmb (Sum.inl i) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, h⟩; cases h)
private lemma emb_inr_inr (v : ℕ →₀ ℕ) (i : ℕ) : v.embDomain inrEmb (Sum.inr i) = v i :=
  Finsupp.embDomain_apply_self _ v i
private lemma mem_vars_monomial {σ R : Type*} [CommRing R] {m : σ →₀ ℕ} {c : R} {x : σ}
    (hx : x ∈ (MvPolynomial.monomial m c).vars) : m x ≠ 0 :=
  let ⟨_, hn, hx⟩ := (MvPolynomial.mem_vars_iff_mem_support _).mp hx
  Finsupp.mem_support_iff.mp <| (Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset hn)) ▸ hx

section PaddedSubspace
/-- Submodule of $R[x; y]$ spanned by `x^α y^β` with `α_i + β_i = lehmerCode π i`. -/
noncomputable def paddedSubspace (R : Type*) [CommRing R] (π : SymmInf) :
    Submodule R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  Submodule.span R {f : MvPolynomial (ℕ ⊕ ℕ) R | ∃ m : ℕ ⊕ ℕ →₀ ℕ,
    (∀ i : ℕ, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i) ∧ f = MvPolynomial.monomial m 1}
lemma paddedSubspace_def (R : Type*) [CommRing R] (π : SymmInf) :
    paddedSubspace R π = Submodule.span R {f : MvPolynomial (ℕ ⊕ ℕ) R | ∃ m : ℕ ⊕ ℕ →₀ ℕ,
      (∀ i : ℕ, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i) ∧
      f = MvPolynomial.monomial m 1} := by rw [paddedSubspace]

/-- Monomial with balanced `(x_i, y_i)` degrees lies in `paddedSubspace R π`. -/
theorem monomial_mem_paddedSubspace {R : Type*} [CommRing R] {π : SymmInf}
    {m : ℕ ⊕ ℕ →₀ ℕ} (hm : ∀ i : ℕ, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i) (c : R) :
    MvPolynomial.monomial m c ∈ paddedSubspace R π := by
  rw [← mul_one c, ← smul_eq_mul, ← MvPolynomial.smul_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)

/-- Support characterization of `paddedSubspace R π`. -/
theorem mem_paddedSubspace_iff {R : Type*} [CommRing R] {π : SymmInf}
    {f : MvPolynomial (ℕ ⊕ ℕ) R} : f ∈ paddedSubspace R π ↔
      ∀ m ∈ f.support, ∀ i : ℕ, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ MvPolynomial.as_sum f ▸
    Submodule.sum_mem _ fun m hm ↦ monomial_mem_paddedSubspace (hf m hm) (f.coeff m)⟩
  induction hf using Submodule.span_induction with
  | mem _ hg => obtain ⟨m, hm, rfl⟩ := hg; exact fun _ h ↦
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)) ▸ hm
  | zero => exact fun _ hm ↦ absurd hm (by simp)
  | add _ _ _ _ h₁ h₂ => exact fun m hm ↦
      (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (h₁ m) (h₂ m)
  | smul _ _ _ hg => exact fun m hm ↦ hg m (MvPolynomial.support_smul hm)
end PaddedSubspace

section Sl2Operators
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R : Type*) [CommRing R]

/-- Derivation $\Delta = \sum_i x_i \partial_{y_i}$ on $R[x; y]$. -/
noncomputable def deltaDeriv : Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) :=
  MvPolynomial.mkDerivation R (Sum.elim (fun _ ↦ 0) (fun i ↦ MvPolynomial.X (Sum.inl i)))
lemma deltaDeriv_def : deltaDeriv R = MvPolynomial.mkDerivation R
    (Sum.elim (fun _ ↦ 0) (fun i ↦ MvPolynomial.X (Sum.inl i))) := by rw [deltaDeriv]
/-- Linear endomorphism $\Delta$ on $R[x; y]$. -/
noncomputable def deltaOp : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) := (deltaDeriv R).toLinearMap
lemma deltaOp_def : deltaOp R = (deltaDeriv R).toLinearMap := by rw [deltaOp]
/-- Derivation $\nabla = \sum_i y_i \partial_{x_i}$ on $R[x; y]$. -/
noncomputable def nablaDeriv : Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) :=
  MvPolynomial.mkDerivation R (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inr i)) (fun _ ↦ 0))
lemma nablaDeriv_def : nablaDeriv R = MvPolynomial.mkDerivation R
    (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inr i)) (fun _ ↦ 0)) := by rw [nablaDeriv]
/-- Linear endomorphism $\nabla$ on $R[x; y]$. -/
noncomputable def nablaOp : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) := (nablaDeriv R).toLinearMap
lemma nablaOp_def : nablaOp R = (nablaDeriv R).toLinearMap := by rw [nablaOp]
/-- Cartan derivation $H = \sum_i (x_i \partial_{x_i} - y_i \partial_{y_i})$ on $R[x; y]$. -/
noncomputable def hDeriv : Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) :=
  MvPolynomial.mkDerivation R
    (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun i ↦ -MvPolynomial.X (Sum.inr i)))
lemma hDeriv_def : hDeriv R = MvPolynomial.mkDerivation R (Sum.elim
    (fun i ↦ MvPolynomial.X (Sum.inl i)) (fun i ↦ -MvPolynomial.X (Sum.inr i))) := by rw [hDeriv]
/-- Linear endomorphism $H$ on $R[x; y]$. -/
noncomputable def hOp : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R) := (hDeriv R).toLinearMap
lemma hOp_def : hOp R = (hDeriv R).toLinearMap := by rw [hOp]

variable {R}
@[simp] theorem deltaOp_X_inl (i : ℕ) :
    deltaOp R (MvPolynomial.X (Sum.inl i)) = 0 := by simp [deltaOp_def, deltaDeriv_def]
@[simp] theorem deltaOp_X_inr (i : ℕ) : deltaOp R (MvPolynomial.X (Sum.inr i)) =
    MvPolynomial.X (Sum.inl i) := by simp [deltaOp_def, deltaDeriv_def]
@[simp] theorem nablaOp_X_inl (i : ℕ) : nablaOp R (MvPolynomial.X (Sum.inl i)) =
    MvPolynomial.X (Sum.inr i) := by simp [nablaOp_def, nablaDeriv_def]
@[simp] theorem nablaOp_X_inr (i : ℕ) :
    nablaOp R (MvPolynomial.X (Sum.inr i)) = 0 := by simp [nablaOp_def, nablaDeriv_def]
@[simp] theorem hOp_X_inl (i : ℕ) : hOp R (MvPolynomial.X (Sum.inl i)) =
    MvPolynomial.X (Sum.inl i) := by simp [hOp_def, hDeriv_def]
@[simp] theorem hOp_X_inr (i : ℕ) : hOp R (MvPolynomial.X (Sum.inr i)) =
    -MvPolynomial.X (Sum.inr i) := by simp [hOp_def, hDeriv_def]

/-- Finite-sum partial-derivative expansion of `deltaOp R`. -/
theorem deltaOp_apply (s : Finset ℕ) {f : MvPolynomial (ℕ ⊕ ℕ) R}
    (hs : ∀ i : ℕ, Sum.inr i ∈ f.vars → i ∈ s) :
    deltaOp R f = ∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.pderiv (Sum.inr i) f := by
  let D : Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) := ∑ i ∈ s,
    (MvPolynomial.X (Sum.inl i) : MvPolynomial (ℕ ⊕ ℕ) R) • MvPolynomial.pderiv (Sum.inr i)
  rw [show ∑ i ∈ s, _ = D f by simp [D, smul_eq_mul], deltaOp_def]
  refine MvPolynomial.derivation_eq_of_forall_mem_vars fun x hx ↦ ?_
  rcases x with j | j; · simp [D, deltaDeriv_def]
  simp only [D, deltaDeriv_def, MvPolynomial.mkDerivation_X, Sum.elim_inr, sum_apply, smul_apply,
    MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_apply, Sum.inr.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s j]; simp [hs j hx]

/-- Finite-sum partial-derivative expansion of `nablaOp R`. -/
theorem nablaOp_apply (s : Finset ℕ) {f : MvPolynomial (ℕ ⊕ ℕ) R}
    (hs : ∀ i : ℕ, Sum.inl i ∈ f.vars → i ∈ s) :
    nablaOp R f = ∑ i ∈ s, MvPolynomial.X (Sum.inr i) * MvPolynomial.pderiv (Sum.inl i) f := by
  let D : Derivation R (MvPolynomial (ℕ ⊕ ℕ) R) (MvPolynomial (ℕ ⊕ ℕ) R) := ∑ i ∈ s,
    (MvPolynomial.X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) R) • MvPolynomial.pderiv (Sum.inl i)
  rw [show ∑ i ∈ s, _ = D f by simp [D, smul_eq_mul], nablaOp_def]
  refine MvPolynomial.derivation_eq_of_forall_mem_vars fun x hx ↦ ?_
  rcases x with j | j; swap; · simp [D, nablaDeriv_def]
  simp only [D, nablaDeriv_def, MvPolynomial.mkDerivation_X, Sum.elim_inl, sum_apply, smul_apply,
    MvPolynomial.pderiv_X, smul_eq_mul, Pi.single_apply, Sum.inl.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s j]; simp [hs j hx]

/-- Action of `deltaOp R` on a monomial. -/
theorem deltaOp_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (a : R) :
    deltaOp R (MvPolynomial.monomial m a) = m.sum fun x k ↦ match x with
      | Sum.inl _ => 0
      | Sum.inr i => MvPolynomial.monomial
          (m - Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) (a * (k : R)) := by
  rw [deltaOp_def, deltaDeriv_def, Derivation.coeFn_coe, MvPolynomial.mkDerivation_monomial,
    Finsupp.smul_sum]; exact Finsupp.sum_congr fun x _ ↦ by rcases x with i | i <;>
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.smul_monomial]

/-- Action of `nablaOp R` on a monomial. -/
theorem nablaOp_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (a : R) :
    nablaOp R (MvPolynomial.monomial m a) = m.sum fun x k ↦ match x with
      | Sum.inl i => MvPolynomial.monomial
          (m - Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) (a * (k : R))
      | Sum.inr _ => 0 := by
  rw [nablaOp_def, nablaDeriv_def, Derivation.coeFn_coe, MvPolynomial.mkDerivation_monomial,
    Finsupp.smul_sum]; exact Finsupp.sum_congr fun x _ ↦ by rcases x with i | i <;>
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.smul_monomial]

/-- Action of `hOp R` on a monomial. -/
theorem hOp_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (a : R) :
    hOp R (MvPolynomial.monomial m a) = (m.sum fun x k ↦ match x with
        | Sum.inl _ => (k : R) | Sum.inr _ => -(k : R)) • MvPolynomial.monomial m a := by
  rw [hOp_def, hDeriv_def, Derivation.coeFn_coe, MvPolynomial.mkDerivation_monomial,
    Finsupp.smul_sum]; simp only [Finsupp.sum]; rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h1 : Finsupp.single x 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
  rcases x with i | i <;> simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial, tsub_add_cancel_of_le h1, mul_comm a]

private lemma derivation_lie_eq {σ : Type*}
    (D₁ D₂ D₃ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hX : ∀ x : σ, D₁ (D₂ (MvPolynomial.X x)) - D₂ (D₁ (MvPolynomial.X x)) =
      D₃ (MvPolynomial.X x)) : ⁅D₁.toLinearMap, D₂.toLinearMap⁆ = D₃.toLinearMap := by
  rw [← sub_eq_zero]
  let D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
    { toLinearMap := ⁅D₁.toLinearMap, D₂.toLinearMap⁆ - D₃.toLinearMap
      map_one_eq_zero' := by simp [Ring.lie_def, mul_apply_eq_comp]
      leibniz' := fun a b ↦ by simp only [LinearMap.sub_apply, Ring.lie_def, mul_apply_eq_comp,
        Derivation.coeFn_coe, Derivation.leibniz, map_add, smul_eq_mul]; ring }
  simpa [D] using congrArg Derivation.toLinearMap (MvPolynomial.derivation_ext (D₁ := D) (D₂ := 0)
    fun x ↦ by simpa [D, Ring.lie_def, mul_apply_eq_comp, sub_eq_zero] using hX x)

variable (R)
/-- Commutator relation `[Δ, ∇] = H`. -/
theorem lie_deltaOp_nablaOp : ⁅deltaOp R, nablaOp R⁆ = hOp R := by
  rw [deltaOp_def, nablaOp_def, hOp_def]
  exact derivation_lie_eq (deltaDeriv R) (nablaDeriv R) (hDeriv R) fun x ↦ by
    rcases x with i | i <;> simp [deltaDeriv_def, nablaDeriv_def, hDeriv_def]
/-- Commutator relation `[H, Δ] = 2 • Δ`. -/
theorem lie_hOp_deltaOp : ⁅hOp R, deltaOp R⁆ = 2 • deltaOp R := by
  rw [hOp_def, deltaOp_def]
  exact (derivation_lie_eq (hDeriv R) (deltaDeriv R) (2 • deltaDeriv R) fun x ↦ by
    rcases x with i | i <;> simp [hDeriv_def, deltaDeriv_def, two_smul]).trans
    (LinearMap.ext fun _ ↦ by simp [two_smul])
/-- Commutator relation `[H, ∇] = -(2 • ∇)`. -/
theorem lie_hOp_nablaOp : ⁅hOp R, nablaOp R⁆ = -(2 • nablaOp R) := by
  rw [hOp_def, nablaOp_def]
  exact (derivation_lie_eq (hDeriv R) (nablaDeriv R) (-(2 • nablaDeriv R)) fun x ↦ by
    rcases x with i | i <;> simp [hDeriv_def, nablaDeriv_def, two_smul, sub_eq_add_neg]).trans
    (LinearMap.ext fun _ ↦ by simp [two_smul])

/-- `(hOp R, deltaOp R, nablaOp R)` forms an `sl₂` triple when `R` is nontrivial. -/
theorem isSl2Triple_ops [Nontrivial R] : IsSl2Triple (hOp R) (deltaOp R) (nablaOp R) :=
  ⟨fun hz ↦ MvPolynomial.X_ne_zero (R := R) (Sum.inl 0 : ℕ ⊕ ℕ) (by
    simpa using LinearMap.congr_fun hz (MvPolynomial.X (Sum.inl 0))),
    lie_deltaOp_nablaOp R, lie_hOp_deltaOp R, lie_hOp_nablaOp R⟩
variable {R}
private lemma span_mem_of_monomial {π : SymmInf} (T : Module.End R (MvPolynomial (ℕ ⊕ ℕ) R))
    (hmono : ∀ m : ℕ ⊕ ℕ →₀ ℕ, (∀ i : ℕ, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i) →
      T (MvPolynomial.monomial m 1) ∈ paddedSubspace R π)
    {f : MvPolynomial (ℕ ⊕ ℕ) R} (hf : f ∈ paddedSubspace R π) : T f ∈ paddedSubspace R π := by
  induction hf using Submodule.span_induction with
  | mem _ hg => obtain ⟨m, hm, rfl⟩ := hg; exact hmono m hm
  | zero => simp | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
/-- `deltaOp R` preserves `paddedSubspace R π`. -/
theorem deltaOp_mem_paddedSubspace {π : SymmInf} {f : MvPolynomial (ℕ ⊕ ℕ) R}
    (hf : f ∈ paddedSubspace R π) : deltaOp R f ∈ paddedSubspace R π :=
  span_mem_of_monomial (deltaOp R) (fun m hm ↦ by
    rw [deltaOp_monomial]; exact Submodule.sum_mem _ fun x hx ↦ by
      rcases x with i | i; · exact Submodule.zero_mem _
      refine monomial_mem_paddedSubspace (fun j ↦ ?_) _
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx); have := hm j
      if hij : j = i then (subst hij; simp; omega) else (simp [*])) hf
/-- `nablaOp R` preserves `paddedSubspace R π`. -/
theorem nablaOp_mem_paddedSubspace {π : SymmInf} {f : MvPolynomial (ℕ ⊕ ℕ) R}
    (hf : f ∈ paddedSubspace R π) : nablaOp R f ∈ paddedSubspace R π :=
  span_mem_of_monomial (nablaOp R) (fun m hm ↦ by
    rw [nablaOp_monomial]; exact Submodule.sum_mem _ fun x hx ↦ by
      rcases x with i | i; swap; · exact Submodule.zero_mem _
      refine monomial_mem_paddedSubspace (fun j ↦ ?_) _
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx); have := hm j
      if hij : j = i then (subst hij; simp; omega) else (simp [*])) hf
/-- `hOp R` preserves `paddedSubspace R π`. -/
theorem hOp_mem_paddedSubspace {π : SymmInf} {f : MvPolynomial (ℕ ⊕ ℕ) R}
    (hf : f ∈ paddedSubspace R π) : hOp R f ∈ paddedSubspace R π :=
  span_mem_of_monomial (hOp R) (fun m hm ↦ by
    rw [hOp_monomial]; exact Submodule.smul_mem _ _ (monomial_mem_paddedSubspace hm 1)) hf
variable (R)
/-- Restriction of `deltaOp R` to `paddedSubspace R π`. -/
noncomputable def paddedDeltaOp (π : SymmInf) : Module.End R (paddedSubspace R π) :=
  (deltaOp R).restrict fun _ hf ↦ deltaOp_mem_paddedSubspace hf
lemma paddedDeltaOp_def (π : SymmInf) : paddedDeltaOp R π =
    (deltaOp R).restrict fun _ hf ↦ deltaOp_mem_paddedSubspace hf := by rw [paddedDeltaOp]
/-- Restriction of `nablaOp R` to `paddedSubspace R π`. -/
noncomputable def paddedNablaOp (π : SymmInf) : Module.End R (paddedSubspace R π) :=
  (nablaOp R).restrict fun _ hf ↦ nablaOp_mem_paddedSubspace hf
lemma paddedNablaOp_def (π : SymmInf) : paddedNablaOp R π =
    (nablaOp R).restrict fun _ hf ↦ nablaOp_mem_paddedSubspace hf := by rw [paddedNablaOp]
/-- Restriction of `hOp R` to `paddedSubspace R π`. -/
noncomputable def paddedHOp (π : SymmInf) : Module.End R (paddedSubspace R π) :=
  (hOp R).restrict fun _ hf ↦ hOp_mem_paddedSubspace hf
lemma paddedHOp_def (π : SymmInf) : paddedHOp R π =
    (hOp R).restrict fun _ hf ↦ hOp_mem_paddedSubspace hf := by rw [paddedHOp]
/-- Commutator relation `[Δ, ∇] = H` on `paddedSubspace R π`. -/
theorem lie_paddedDeltaOp_paddedNablaOp (π : SymmInf) :
    ⁅paddedDeltaOp R π, paddedNablaOp R π⁆ = paddedHOp R π := LinearMap.ext fun ⟨x, _⟩ ↦
  Subtype.ext <| by simpa [Ring.lie_def, paddedDeltaOp_def, paddedNablaOp_def, paddedHOp_def,
    mul_apply_eq_comp] using LinearMap.congr_fun (lie_deltaOp_nablaOp R) x
/-- Commutator relation `[H, Δ] = 2 • Δ` on `paddedSubspace R π`. -/
theorem lie_paddedHOp_paddedDeltaOp (π : SymmInf) :
    ⁅paddedHOp R π, paddedDeltaOp R π⁆ = 2 • paddedDeltaOp R π := LinearMap.ext fun ⟨x, _⟩ ↦
  Subtype.ext <| by simpa [Ring.lie_def, paddedDeltaOp_def, paddedHOp_def, mul_apply_eq_comp,
    two_smul] using LinearMap.congr_fun (lie_hOp_deltaOp R) x
/-- Commutator relation `[H, ∇] = -(2 • ∇)` on `paddedSubspace R π`. -/
theorem lie_paddedHOp_paddedNablaOp (π : SymmInf) :
    ⁅paddedHOp R π, paddedNablaOp R π⁆ = -(2 • paddedNablaOp R π) := LinearMap.ext fun ⟨x, _⟩ ↦
  Subtype.ext <| by simpa [Ring.lie_def, paddedNablaOp_def, paddedHOp_def, mul_apply_eq_comp,
    two_smul] using LinearMap.congr_fun (lie_hOp_nablaOp R) x
variable {R}
/-- `(paddedHOp R π, paddedDeltaOp R π, paddedNablaOp R π)` forms an `sl₂` triple when
`(2 : R) ≠ 0` and `π ≠ 1`. -/
theorem isSl2Triple_paddedOps (h2 : (2 : R) ≠ 0) {π : SymmInf} (hπne : π ≠ 1) :
    IsSl2Triple (paddedHOp R π) (paddedDeltaOp R π) (paddedNablaOp R π) := by
  refine ⟨fun hzero ↦ ?_, lie_paddedDeltaOp_paddedNablaOp R π,
    lie_paddedHOp_paddedDeltaOp R π, lie_paddedHOp_paddedNablaOp R π⟩
  obtain ⟨i₀, _⟩ : ∃ i₀ : ℕ, 0 < lehmerCode π i₀ := by_contra fun hno ↦ hπne <|
    lehmerCode_injective <| (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero
      (not_exists.mp hno i |> Nat.le_of_not_lt)).trans lehmerCode_one.symm
  let m₀ := (lehmerCode π).embDomain inlEmb
  let m := m₀ - Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₀) 1
  have hm : ∀ i, m (Sum.inl i) + m (Sum.inr i) = lehmerCode π i := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [m, m₀, hi, emb_inl_inl, emb_inl_inr]; omega
  have hvars : ∀ i, Sum.inr i ∈ (MvPolynomial.monomial m (1 : R)).vars → i ∈ ({i₀} : Finset ℕ) :=
    fun i hi ↦ Finset.mem_singleton.mpr <| by_contra fun hne ↦ by
      have := mem_vars_monomial hi; simp [m, m₀, hne, emb_inl_inr] at this
  have hcomm := lie_paddedHOp_paddedDeltaOp R π; rw [hzero, zero_lie] at hcomm
  have hv := congrArg Subtype.val
    (LinearMap.congr_fun hcomm ⟨MvPolynomial.monomial m 1, monomial_mem_paddedSubspace hm 1⟩)
  have hmeq : Finsupp.single (Sum.inl i₀) 1 + (m - Finsupp.single (Sum.inr i₀) 1) = m₀ := by
    ext x; rcases x with j | j <;> by_cases hj : j = i₀ <;>
      simp [m, m₀, hj, emb_inl_inl, emb_inl_inr]; omega
  rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, two_smul, LinearMap.add_apply,
    Submodule.coe_add, paddedDeltaOp_def, LinearMap.coe_restrict_apply,
    deltaOp_apply {i₀} hvars, Finset.sum_singleton, MvPolynomial.pderiv_monomial, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, hmeq,
    show m (Sum.inr i₀) = 1 by simp [m, m₀, emb_inl_inr], Nat.cast_one, mul_one, one_mul,
    ← map_add (MvPolynomial.monomial m₀), one_add_one_eq_two] at hv
  exact h2 (MvPolynomial.monomial_eq_zero.mp hv.symm)
end Sl2Operators

section SumPDeriv
variable (R : Type*) [CommRing R]

/-- The total $x$-derivative $\sum_i \partial_{x_i}$ on $R[x]$. -/
noncomputable def sumPDeriv : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun _ ↦ 1
lemma sumPDeriv_def : sumPDeriv R = MvPolynomial.mkDerivation R fun _ ↦ 1 := by rw [sumPDeriv]
variable {R}
@[simp] theorem sumPDeriv_X (i : ℕ) : sumPDeriv R (MvPolynomial.X i) = 1 := by simp [sumPDeriv_def]

/-- Expansion of `sumPDeriv R f` as a finite sum of `pderiv i f` over any `s ⊇ f.vars`. -/
theorem sumPDeriv_eq_sum {s : Finset ℕ} {f : MvPolynomial ℕ R} (hs : f.vars ⊆ s) :
    sumPDeriv R f = ∑ i ∈ s, MvPolynomial.pderiv i f := by
  let D : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) := ∑ i ∈ s, MvPolynomial.pderiv i
  rw [show ∑ i ∈ s, MvPolynomial.pderiv i f = D f by simp [D], sumPDeriv_def]
  exact MvPolynomial.derivation_eq_of_forall_mem_vars fun i hi ↦ by simp [D, hs hi]
/-- Expansion of `sumPDeriv R f` as `∑ i ∈ f.vars, pderiv i f`. -/
theorem sumPDeriv_apply (f : MvPolynomial ℕ R) :
    sumPDeriv R f = ∑ i ∈ f.vars, MvPolynomial.pderiv i f := sumPDeriv_eq_sum Finset.Subset.rfl
/-- Action of `sumPDeriv R` on a monomial. -/
theorem sumPDeriv_monomial (m : ℕ →₀ ℕ) (a : R) :
    sumPDeriv R (MvPolynomial.monomial m a) =
      m.sum fun i k ↦ MvPolynomial.monomial (m - Finsupp.single i 1) (a * (k : R)) := by
  rw [sumPDeriv_def, MvPolynomial.mkDerivation_monomial, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun i _ ↦ by simp [MvPolynomial.smul_monomial, smul_eq_mul]
/-- `sumPDeriv R` commutes with `MvPolynomial.rename σ`. -/
theorem sumPDeriv_rename (σ : ℕ → ℕ) (f : MvPolynomial ℕ R) :
    sumPDeriv R (MvPolynomial.rename σ f) = MvPolynomial.rename σ (sumPDeriv R f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ _ hp => simp [map_mul, Derivation.leibniz, smul_eq_mul, hp]
/-- `sumPDeriv R` commutes with adjacent divided differences `adjNatDivDiff R r`. -/
theorem sumPDeriv_adjNatDivDiff (r : ℕ) (f : MvPolynomial ℕ R) :
    sumPDeriv R (adjNatDivDiff R r f) = adjNatDivDiff R r (sumPDeriv R f) := by
  symm; rw [adjNatDivDiff_eq_iff]
  have h1 := congrArg (sumPDeriv R) (mul_adjNatDivDiff (S := R) r f)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, sumPDeriv_X, sumPDeriv_X,
    sub_self, mul_zero, add_zero, map_sub, sumPDeriv_rename] at h1; exact h1
/-- `sumPDeriv R` commutes with general divided differences `divDiff R u`. -/
theorem sumPDeriv_divDiff (u : SymmInf) (f : MvPolynomial ℕ R) :
    sumPDeriv R (divDiff R u f) = divDiff R u (sumPDeriv R f) := by
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word u
  rw [divDiff_eq_prod_of_reduced hprod hlen]; clear hprod hlen
  induction L generalizing f with
  | nil => simp
  | cons _ _ ih => simp [mul_apply_eq_comp, sumPDeriv_adjNatDivDiff, ih]

private lemma simpleReflection_mul_longestPerm_eq (n k : ℕ) (hk : k < n) :
    simpleReflection k * longestPerm n = longestPerm n * simpleReflection (n - 1 - k) := by
  ext x; simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
  by_cases hxn : x ≤ n
  · rw [longestPerm_apply_of_le hxn, Equiv.swap_apply_def]; split_ifs
    · rw [show x = n - 1 - k + 1 by omega, Equiv.swap_apply_right,
        longestPerm_apply_of_le (by omega)]; omega
    · rw [show x = n - 1 - k by omega, Equiv.swap_apply_left,
        longestPerm_apply_of_le (by omega)]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), longestPerm_apply_of_le hxn]
  · rw [longestPerm_apply_of_gt (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), longestPerm_apply_of_gt (by omega)]

private lemma simpleReflection_mul_longestPerm_props {n k : ℕ} (hk : k < n) :
    lehmerCode (simpleReflection k * longestPerm n) =
      lehmerCode (longestPerm n) - Finsupp.single (n - 1 - k) 1 ∧
    IsDominant (simpleReflection k * longestPerm n) ∧
    coxeterLength (simpleReflection k * longestPerm n) + 1 = coxeterLength (longestPerm n) := by
  set j := n - 1 - k; set u := simpleReflection k * longestPerm n
  have hmul : u = longestPerm n * simpleReflection j := simpleReflection_mul_longestPerm_eq n k hk
  have hu_mul : u * simpleReflection j = longestPerm n := by
    rw [hmul, mul_assoc, simpleReflection_mul_self, mul_one]
  have hult : (u : Equiv.Perm ℕ) j < (u : Equiv.Perm ℕ) (j + 1) := by
    simp only [hmul, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      coe_simpleReflection, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [longestPerm_apply_of_le (by omega), longestPerm_apply_of_le (by omega)]; omega
  have hstep := lehmerCode_mul_simpleReflection_of_lt hult
  have hjc := lehmerCode_longestPerm_of_le (n := n) (i := j) (by omega)
  have hj1c := lehmerCode_longestPerm_of_le (n := n) (i := j + 1) (by omega)
  have hcode : lehmerCode u = lehmerCode (longestPerm n) - Finsupp.single j 1 := by
    ext r; have hr := hstep r; have h1 := hstep (j + 1); have h0 := hstep j
    rw [hu_mul] at hr h1 h0; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hrj : r = j
    · subst hrj; rw [ite_eq_right (by omega), ite_eq_left rfl, hj1c] at h1
      rw [ite_eq_left rfl, hjc]; omega
    · rw [ite_eq_right (Ne.symm hrj)]
      by_cases hrj1 : r = j + 1
      · subst hrj1; rw [ite_eq_left rfl, hjc] at h0; rw [hj1c]; omega
      · rw [ite_eq_right hrj, ite_eq_right hrj1] at hr; simp [hr]
  refine ⟨hcode, (isDominant_iff_succ_le u).mpr fun r ↦ ?_,
    by rw [← hu_mul, coxeterLength_mul_simpleReflection_of_lt hult]⟩
  rw [hcode]; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
  have hdl := (isDominant_iff_succ_le (longestPerm n)).mp (isDominant_longestPerm n) r
  by_cases h1 : j = r + 1
  · have hle := lehmerCode_longestPerm_of_le (n := n) (i := r) (by omega)
    rw [ite_eq_left h1, ite_eq_right (by omega), ← h1, hjc, hle]; omega
  · by_cases h2 : j = r
    · rw [ite_eq_right h1, ite_eq_left h2, ← h2, hjc, hj1c]; omega
    · rw [ite_eq_right h1, ite_eq_right h2]; simp [hdl]

variable (R)
private lemma sumPDeriv_schubertPoly_longestPerm (n : ℕ) :
    sumPDeriv R (schubertPoly R (longestPerm n)) = ∑ k ∈ Finset.range n,
      ((k + 1 : ℕ) : R) • schubertPoly R (simpleReflection k * longestPerm n) := by
  rw [schubertPoly_longestPerm, sumPDeriv_monomial]
  have hsupp : (lehmerCode (longestPerm n)).support = Finset.range n := Finset.ext fun i ↦ by
    simp only [Finsupp.mem_support_iff, Finset.mem_range]
    by_cases hi : i ≤ n <;> [rw [lehmerCode_longestPerm_of_le hi];
      rw [lehmerCode_longestPerm_of_gt (by omega)]] <;> omega
  rw [Finsupp.sum, hsupp, ← Finset.sum_range_reflect (fun k ↦
    ((k + 1 : ℕ) : R) • schubertPoly R (simpleReflection k * longestPerm n)) n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have := Finset.mem_range.mp hj
  obtain ⟨hcode, hdom, _⟩ :=
    simpleReflection_mul_longestPerm_props (n := n) (k := n - 1 - j) (by omega)
  rw [show n - 1 - (n - 1 - j) = j by omega] at hcode
  rw [schubertPoly_of_isDominant hdom, hcode, lehmerCode_longestPerm_of_le (by omega),
    show n - 1 - j + 1 = n - j by omega, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]

/-- Total $x$-derivative of a single Schubert polynomial (`w ∈ symmSubgroup n`). -/
theorem sumPDeriv_schubertPoly {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) : sumPDeriv R (schubertPoly R w) = ∑ k ∈ (Finset.range n).filter
        (fun k ↦ coxeterLength (simpleReflection k * w) < coxeterLength w),
      ((k + 1 : ℕ) : R) • schubertPoly R (simpleReflection k * w) := by
  have hw1 := symmSubgroup_mono (Nat.le_succ n) hw
  have hbase := congrArg (divDiff R (w⁻¹ * longestPerm n)) (sumPDeriv_schubertPoly_longestPerm R n)
  rw [← sumPDeriv_divDiff, ← schubertPoly_eq_divDiff_longestPerm hw1, map_sum] at hbase
  have hlen_w := coxeterLength_inv_mul_longestPerm_add hw1
  have hlen_c := coxeterLength_longestPerm n
  have hterm (k : ℕ) (hk : k < n) :
      divDiff R (w⁻¹ * longestPerm n) (((k + 1 : ℕ) : R) •
        schubertPoly R (simpleReflection k * longestPerm n)) =
      if coxeterLength (simpleReflection k * w) < coxeterLength w then
        ((k + 1 : ℕ) : R) • schubertPoly R (simpleReflection k * w) else 0 := by
    obtain ⟨_, _, htop⟩ := simpleReflection_mul_longestPerm_props hk
    have hconj : (simpleReflection k * longestPerm n) * (w⁻¹ * longestPerm n)⁻¹ =
        simpleReflection k * w := by rw [mul_inv_rev, longestPerm_inv, inv_inv, mul_assoc,
      ← mul_assoc (longestPerm n), longestPerm_mul_self, one_mul]
    rw [LinearMap.map_smul, divDiff_schubertPoly, hconj]
    by_cases hlt : coxeterLength (simpleReflection k * w) < coxeterLength w
    · have hadd : coxeterLength (simpleReflection k * w) + 1 = coxeterLength w := by
        rw [← coxeterLength_inv (simpleReflection k * w), mul_inv_rev, simpleReflection_inv,
          ← coxeterLength_inv w] at hlt ⊢
        exact coxeterLength_mul_simpleReflection_add_one_of_gt
          (coxeterLength_mul_simpleReflection_lt_iff.mp hlt)
      rw [ite_eq_left (by omega), ite_eq_left hlt]
    · rw [ite_eq_right (by omega), ite_eq_right hlt, smul_zero]
  rw [hbase, Finset.sum_congr rfl (fun k hk ↦ hterm k (Finset.mem_range.mp hk)),
    ← Finset.sum_filter]

private lemma leftDescent_lt_of_mem {n k : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (hlt : coxeterLength (simpleReflection k * w) < coxeterLength w) : k < n := by
  rw [← coxeterLength_inv (simpleReflection k * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w] at hlt; have hperm := coxeterLength_mul_simpleReflection_lt_iff.mp hlt
  by_contra! hkn; rw [(inv_mem hw) k hkn, (inv_mem hw) (k + 1) (by omega)] at hperm; omega

private lemma leftDescents_subset_support_lehmerCode_inv {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) : (lehmerCode w⁻¹).support.filter (fun k ↦
      coxeterLength (simpleReflection k * w) < coxeterLength w) = (Finset.range n).filter
      (fun k ↦ coxeterLength (simpleReflection k * w) < coxeterLength w) := by
  ext k; simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_range]
  refine and_congr_left fun hlt ↦ ⟨fun _ ↦ leftDescent_lt_of_mem hw hlt, fun hkn ↦ ?_⟩
  rw [← coxeterLength_inv (simpleReflection k * w), mul_inv_rev, simpleReflection_inv,
    ← coxeterLength_inv w] at hlt; have hperm := coxeterLength_mul_simpleReflection_lt_iff.mp hlt
  rw [lehmerCode_apply_eq_card_Ioo (inv_mem hw)]; refine Nat.ne_of_gt <| Finset.card_pos.mpr
    ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self k, by
      by_contra! hkn1; have h1 := (inv_mem hw) (k + 1) hkn1
      have h2 := apply_lt_of_mem_symmSubgroup (inv_mem hw) hkn; omega⟩, hperm⟩⟩

/-- Total $x$-derivative of a single Schubert polynomial (independent of `symmSubgroup n`). -/
theorem sumPDeriv_schubertPoly_eq_sum (w : SymmInf) :
    sumPDeriv R (schubertPoly R w) =
      ∑ k ∈ (lehmerCode w⁻¹).support.filter
          (fun k ↦ coxeterLength (simpleReflection k * w) < coxeterLength w),
        ((k + 1 : ℕ) : R) • schubertPoly R (simpleReflection k * w) := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [leftDescents_subset_support_lehmerCode_inv hw]; exact sumPDeriv_schubertPoly R hw
end SumPDeriv

section HomogenizationAndNabla

private noncomputable def padExp (π : SymmInf) (m : ℕ →₀ ℕ) : ℕ ⊕ ℕ →₀ ℕ :=
  m.embDomain inlEmb + (lehmerCode π - m).embDomain inrEmb

/-- Homogenization of `f ∈ R[x]` to a `π`-padded polynomial in `R[x; y]`. -/
noncomputable def padPoly (R : Type*) [CommRing R] (π : SymmInf) (f : MvPolynomial ℕ R) :
    MvPolynomial (ℕ ⊕ ℕ) R :=
  ∑ m ∈ f.support, MvPolynomial.monomial (padExp π m) (f.coeff m)
lemma padPoly_def (R : Type*) [CommRing R] (π : SymmInf) (f : MvPolynomial ℕ R) :
    padPoly R π f = ∑ m ∈ f.support, MvPolynomial.monomial
      (m.embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
        (lehmerCode π - m).embDomain ⟨Sum.inr, Sum.inr_injective⟩) (f.coeff m) := by
  rw [padPoly]; simp only [padExp]
@[simp] theorem padPoly_zero (R : Type*) [CommRing R] (π : SymmInf) :
    padPoly R π 0 = 0 := by simp [padPoly_def]
private lemma padPoly_eq_sum_subset {R : Type*} [CommRing R] (π : SymmInf)
    (f : MvPolynomial ℕ R) {s : Finset (ℕ →₀ ℕ)} (hs : f.support ⊆ s) :
    padPoly R π f = ∑ m ∈ s, MvPolynomial.monomial (padExp π m) (f.coeff m) := by
  rw [padPoly]; exact Finset.sum_subset hs fun m _ hm ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero]
theorem padPoly_add (R : Type*) [CommRing R] (π : SymmInf) (f g : MvPolynomial ℕ R) :
    padPoly R π (f + g) = padPoly R π f + padPoly R π g := by
  rw [padPoly_eq_sum_subset (s := f.support ∪ g.support) π (f + g) MvPolynomial.support_add,
    padPoly_eq_sum_subset (s := f.support ∪ g.support) π f Finset.subset_union_left,
    padPoly_eq_sum_subset (s := f.support ∪ g.support) π g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [map_add]
theorem padPoly_sub (R : Type*) [CommRing R] (π : SymmInf) (f g : MvPolynomial ℕ R) :
    padPoly R π (f - g) = padPoly R π f - padPoly R π g :=
  eq_sub_of_add_eq (by rw [← padPoly_add, sub_add_cancel])
theorem padPoly_smul (R : Type*) [CommRing R] (π : SymmInf) (a : R) (f : MvPolynomial ℕ R) :
    padPoly R π (a • f) = a • padPoly R π f := by
  rw [padPoly_eq_sum_subset π (a • f) MvPolynomial.support_smul, padPoly, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]
theorem padPoly_sum {R ι : Type*} [CommRing R] (π : SymmInf) (s : Finset ι)
    (g : ι → MvPolynomial ℕ R) : padPoly R π (∑ i ∈ s, g i) = ∑ i ∈ s, padPoly R π (g i) :=
  map_sum ({ toFun := padPoly R π, map_zero' := padPoly_zero R π, map_add' := padPoly_add R π } :
    MvPolynomial ℕ R →+ MvPolynomial (ℕ ⊕ ℕ) R) g s
theorem padPoly_monomial (R : Type*) [CommRing R] (π : SymmInf) (m : ℕ →₀ ℕ) (c : R) :
    padPoly R π (MvPolynomial.monomial m c) = MvPolynomial.monomial
      (m.embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
        (lehmerCode π - m).embDomain ⟨Sum.inr, Sum.inr_injective⟩) c := by
  rw [padPoly_eq_sum_subset (s := {m}) π _ MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]; simp [padExp]

/-- Homogenizing a polynomial with monomials bounded by `lehmerCode π` lies in `paddedSubspace`. -/
theorem padPoly_mem_paddedSubspace {R : Type*} [CommRing R] {π : SymmInf}
    {f : MvPolynomial ℕ R} (hf : ∀ m ∈ f.support, ∀ i : ℕ, m i ≤ lehmerCode π i) :
    padPoly R π f ∈ paddedSubspace R π := by
  rw [padPoly]; exact Submodule.sum_mem _ fun m hm ↦ monomial_mem_paddedSubspace (fun i ↦ by
    have := hf m hm i; simp [padExp, emb_inl_inl, emb_inl_inr, emb_inr_inl, emb_inr_inr]; omega) _
/-- Evaluating `y_i ↦ 1` on `padPoly R π f` recovers `f`. -/
theorem evalYOne_padPoly (R : Type*) [CommRing R] (π : SymmInf) (f : MvPolynomial ℕ R) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial ℕ R)))
      (padPoly R π f) = f := by
  rw [padPoly, map_sum]; conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]; congr 1; simp only [padExp]
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_embDomain, Finsupp.prod_embDomain]; simp [Finsupp.prod]
/-- Fraction-field formula `y^{c(π)} * f(x/y) = padPoly R π f`. -/
theorem yPow_mul_aeval_div_eq_padPoly {R : Type*} [CommRing R] [IsDomain R] {π : SymmInf}
    {f : MvPolynomial ℕ R} (hf : ∀ m ∈ f.support, ∀ i : ℕ, m i ≤ lehmerCode π i) :
    let K := FractionRing (MvPolynomial (ℕ ⊕ ℕ) R)
    (∏ i ∈ (lehmerCode π).support, algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K
        (MvPolynomial.X (Sum.inr i)) ^ lehmerCode π i) *
      MvPolynomial.aeval (fun i ↦ algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K
        (MvPolynomial.X (Sum.inl i)) / algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K
        (MvPolynomial.X (Sum.inr i))) f =
      algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K (padPoly R π f) := by
  intro K; let yK i := algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K (MvPolynomial.X (Sum.inr i))
  have hy : ∀ i, yK i ≠ 0 := fun i h ↦ MvPolynomial.X_ne_zero (Sum.inr i)
    ((IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial (ℕ ⊕ ℕ) R) (K := K)).mp h)
  conv_lhs => rhs; rw [MvPolynomial.as_sum f]
  rw [map_sum, Finset.mul_sum, padPoly, map_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsm : m.support ⊆ (lehmerCode π).support := fun i hi ↦ Finsupp.mem_support_iff.mpr
    (by have := Finsupp.mem_support_iff.mp hi; have := hf m hm i; omega)
  have hss : (lehmerCode π - m).support ⊆ (lehmerCode π).support := fun i hi ↦
    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hi; simp at this; omega)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply R _ K, mul_left_comm]; congr 1
  rw [Finsupp.prod_of_support_subset _ hsm _ (fun _ _ ↦ pow_zero _), ← Finset.prod_mul_distrib]
  simp only [padExp]
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), map_mul,
    Finsupp.prod_embDomain, Finsupp.prod_embDomain, map_finsuppProd, map_finsuppProd,
    Finsupp.prod_of_support_subset _ hsm _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ hss _ (fun _ _ ↦ by simp), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [map_pow, div_pow]
  rw [← Nat.sub_add_cancel (hf m hm i), pow_add, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (hy i)), mul_comm (yK i ^ _)]; rfl

/-- `nablaOp R` intertwines homogenization `padPoly R π` with `sumPDeriv R`. -/
theorem nablaOp_padPoly {R : Type*} [CommRing R] {π : SymmInf} {f : MvPolynomial ℕ R}
    (hf : ∀ m ∈ f.support, ∀ i : ℕ, m i ≤ lehmerCode π i) :
    nablaOp R (padPoly R π f) = padPoly R π (sumPDeriv R f) := by
  have hmono (m : ℕ →₀ ℕ) (c : R) (hm : ∀ i : ℕ, m i ≤ lehmerCode π i) :
      nablaOp R (MvPolynomial.monomial (padExp π m) c) =
        padPoly R π (sumPDeriv R (MvPolynomial.monomial m c)) := by
    have hv1 : ∀ i, Sum.inl i ∈ (MvPolynomial.monomial (padExp π m) c).vars → i ∈ m.support :=
      fun i hi ↦ Finsupp.mem_support_iff.mpr <| by
        simpa [padExp, emb_inl_inl, emb_inr_inl] using mem_vars_monomial hi
    have hv2 : (MvPolynomial.monomial m c).vars ⊆ m.support :=
      fun _ hi ↦ Finsupp.mem_support_iff.mpr (mem_vars_monomial hi)
    rw [nablaOp_apply m.support hv1, sumPDeriv_eq_sum hv2, padPoly_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); have := hm i
    have hexp : Finsupp.single (Sum.inr i) 1 + (padExp π m - Finsupp.single (Sum.inl i) 1) =
        padExp π (m - Finsupp.single i 1) := by
      ext x; rcases x with j | j <;> by_cases hij : j = i <;>
        simp [padExp, hij, emb_inl_inl, emb_inl_inr, emb_inr_inl, emb_inr_inr]; omega
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, padPoly_monomial, hexp,
      show (padExp π m) (Sum.inl i) = m i by simp [padExp, emb_inl_inl, emb_inr_inl], one_mul]; rfl
  rw [padPoly, map_sum]; conv_rhs => rw [MvPolynomial.as_sum f, map_sum, padPoly_sum]
  exact Finset.sum_congr rfl fun m hm ↦ hmono m _ (hf m hm)

private lemma schubertPoly_monomial_le_lehmerCode_int {π : SymmInf} (hπ : IsDominant π) :
    ∀ {w : SymmInf}, LeftWeakLE w π →
      ∀ m ∈ (schubertPoly ℤ w).support, ∀ i : ℕ, m i ≤ lehmerCode π i := by
  have hdown {u : SymmInf} {k : ℕ}
      (hu : ∀ m ∈ (schubertPoly ℤ u).support, ∀ i : ℕ, m i ≤ lehmerCode π i)
      (hlt : coxeterLength (simpleReflection k * u) < coxeterLength u) :
      ∀ m ∈ (schubertPoly ℤ (simpleReflection k * u)).support, ∀ i : ℕ, m i ≤ lehmerCode π i := by
    intro m hm i; obtain ⟨n, hun⟩ := exists_mem_symmSubgroup u
    have hle : (((k + 1 : ℕ) : ℤ) • schubertPoly ℤ (simpleReflection k * u)).coeff m ≤
        (sumPDeriv ℤ (schubertPoly ℤ u)).coeff m := by
      rw [sumPDeriv_schubertPoly ℤ hun, MvPolynomial.coeff_sum]
      refine Finset.single_le_sum (N := ℤ) ?_ ?_
      · intro j _; rw [MvPolynomial.coeff_smul, smul_eq_mul]
        exact mul_nonneg (Int.natCast_nonneg _) (coeff_schubertPoly_nonneg _ m)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (leftDescent_lt_of_mem hun hlt), hlt⟩
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hle
    have hne : (sumPDeriv ℤ (schubertPoly ℤ u)).coeff m ≠ 0 := ne_of_gt <| lt_of_lt_of_le
      (mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) (lt_of_le_of_ne
        (coeff_schubertPoly_nonneg _ m) (MvPolynomial.mem_support_iff.mp hm).symm)) hle
    rw [sumPDeriv_apply, MvPolynomial.coeff_sum] at hne
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_pderiv] at hr
    have hb := hu _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hr)) i
    simp only [Finsupp.coe_add, Pi.add_apply] at hb; omega
  intro w hwπ; have hgen := (rightWeakLE_iff_reflTransGen w⁻¹ π⁻¹).mp
    ((leftWeakLE_iff_rightWeakLE_inv w π).mp hwπ)
  generalize hx : w⁻¹ = x at hgen
  suffices ∀ m ∈ (schubertPoly ℤ x⁻¹).support, ∀ i : ℕ, m i ≤ lehmerCode π i by simpa [← hx]
  clear hx; induction hgen using Relation.ReflTransGen.head_induction_on with
  | refl => intro m hm i; rw [inv_inv, schubertPoly_of_isDominant hπ] at hm
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  | @head a b hstep _ ih =>
    obtain ⟨k, rfl, _⟩ := hstep; rw [mul_inv_rev, simpleReflection_inv] at ih
    have heq : a⁻¹ = simpleReflection k * (simpleReflection k * a⁻¹) := by
      rw [← mul_assoc, simpleReflection_mul_self, one_mul]
    rw [heq]; refine hdown ih ?_
    rw [← heq, coxeterLength_inv, ← coxeterLength_inv (simpleReflection k * a⁻¹),
      mul_inv_rev, simpleReflection_inv, inv_inv]; omega

/-- For dominant `π` and `w ≤_L π`, every monomial `x^m` of `schubertPoly R w` satisfies
`m i ≤ lehmerCode π i`. -/
theorem schubertPoly_monomial_le_lehmerCode {R : Type*} [CommRing R] {π w : SymmInf}
    (hπ : IsDominant π) (hwπ : LeftWeakLE w π) :
    ∀ m ∈ (schubertPoly R w).support, ∀ i : ℕ, m i ≤ lehmerCode π i := fun m hm i ↦ by
  rw [← map_schubertPoly (Int.castRingHom R) w, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_map] at hm
  exact schubertPoly_monomial_le_lehmerCode_int hπ hwπ m
    (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, map_zero])) i

/-- The `π`-padded Schubert polynomial $\mathfrak{S}_w^\pi(x; y) \in R[x; y]$. -/
noncomputable def paddedSchubert (R : Type*) [CommRing R] (π w : SymmInf) :
    MvPolynomial (ℕ ⊕ ℕ) R := padPoly R π (schubertPoly R w)
lemma paddedSchubert_def (R : Type*) [CommRing R] (π w : SymmInf) :
    paddedSchubert R π w = padPoly R π (schubertPoly R w) := by rw [paddedSchubert]
/-- Every `π`-padded Schubert polynomial (`π` dominant, `w ≤_L π`) lies in `paddedSubspace R π`. -/
theorem paddedSchubert_mem_paddedSubspace {R : Type*} [CommRing R] {π w : SymmInf}
    (hπ : IsDominant π) (hwπ : LeftWeakLE w π) :
    paddedSchubert R π w ∈ paddedSubspace R π :=
  paddedSchubert_def R π w ▸ padPoly_mem_paddedSubspace (schubertPoly_monomial_le_lehmerCode hπ hwπ)
/-- Over a nontrivial ring, every `paddedSchubert R π w` is nonzero. -/
theorem paddedSchubert_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (π w : SymmInf) :
    paddedSchubert R π w ≠ 0 := fun h0 ↦ schubertPoly_ne_zero w <| by
  simpa [paddedSchubert_def, evalYOne_padPoly] using congrArg
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial ℕ R)))) h0
/-- Theorem (`thm:nabla`, Hamaker–Pechenik–Speyer–Weigandt 2020) for `w ∈ symmSubgroup n`. -/
theorem nablaOp_paddedSchubert (R : Type*) [CommRing R] {n : ℕ} {π w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hπ : IsDominant π) (hwπ : LeftWeakLE w π) :
    nablaOp R (paddedSchubert R π w) = ∑ k ∈ (Finset.range n).filter
        (fun k ↦ coxeterLength (simpleReflection k * w) < coxeterLength w),
      ((k + 1 : ℕ) : R) • paddedSchubert R π (simpleReflection k * w) := by
  rw [paddedSchubert_def, nablaOp_padPoly (schubertPoly_monomial_le_lehmerCode hπ hwπ),
    sumPDeriv_schubertPoly R hw, padPoly_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [padPoly_smul, ← paddedSchubert_def]
/-- `symmSubgroup`-free form of Theorem `thm:nabla`. -/
theorem nablaOp_paddedSchubert_eq_sum (R : Type*) [CommRing R] {π w : SymmInf}
    (hπ : IsDominant π) (hwπ : LeftWeakLE w π) :
    nablaOp R (paddedSchubert R π w) = ∑ k ∈ (lehmerCode w⁻¹).support.filter
        (fun k ↦ coxeterLength (simpleReflection k * w) < coxeterLength w),
      ((k + 1 : ℕ) : R) • paddedSchubert R π (simpleReflection k * w) := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [leftDescents_subset_support_lehmerCode_inv hw]; exact nablaOp_paddedSchubert R hw hπ hwπ
end HomogenizationAndNabla
end Papers.arxiv_2508_11879
