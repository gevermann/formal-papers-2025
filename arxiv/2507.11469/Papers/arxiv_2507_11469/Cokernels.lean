module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.ProjFreeSubmodules
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quotients by `E_t`, `E_{t+1}`, and `E_∞` Submodules

Formalization of Section 4.B of Henry Harman, *"The permutation dimension of
the Klein 4-group"* (`arXiv:2507.11469`):
- **Remark 4.10 (`rem:Esub`)**: non-existence of injective `k[V₄]`-linear maps from `E_t`,
  `E_{t+1}`, and `E_∞` into `M_{2n+1}` and `E_{f,n}` (`f ∉ {t, t + 1}`), together with all six
  cross non-embedding results among `E_{t,n}`, `E_{(t+1),n}`, and `E_{∞,n}`.
- **Image-basis and socle-containment lemmas**: explicit description of `φ(E_t)`, `φ(E_∞)`, and
  `φ(E_{t+1})` inside `E_{t,n}`, `E_{∞,n}`, `E_{(t+1),n}`, and `W_{2n+1}`, showing each embedding
  contains a canonical nonzero socle vector.
- **Lemma 4.11 (`lem:cokerE`)**: cokernels `E_{t,n} / φ(E_t) ≃ E_{t,n-1}`,
  `E_{∞,n} / φ'(E_∞) ≃ E_{∞,n-1}`, and `E_{(t+1),n} / φ''(E_{t+1}) ≃ E_{(t+1),n-1}` for `n ≥ 2`.
- **Lemma 4.12 (`lem:cokerW`)**: cokernels `W_{2n+1} / φ(E_t) ≃ W_{2n-1}`,
  `W_{2n+1} / φ'(E_∞) ≃ W_{2n-1}`, and `W_{2n+1} / φ''(E_{t+1}) ≃ W_{2n-1}` for `n ≥ 2`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section BasisAndQuotientHelpers

/-- Partial sum `γ_i = ∑_{j=0}^i α_j` of the coefficients of `(X + 1)^n ∈ k[X]`
(Proposition 4.6, Lemma 4.11). -/
noncomputable def et1Gamma (k : Type*) [Field k] (n : ℕ)
    (i : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree) : k :=
  ∑ j : Fin (i.val + 1), ((Polynomial.X + 1 : k[X]) ^ n).coeff j.val

private lemma poly_X_add_one_props (k : Type*) [Field k] :
    (Polynomial.X + 1 : k[X]).Monic ∧ Irreducible (Polynomial.X + 1 : k[X]) ∧
      (Polynomial.X + 1 : k[X]).natDegree = 1 := by
  rw [← Polynomial.C_1]
  exact ⟨Polynomial.monic_X_add_C 1,
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1),
    Polynomial.natDegree_X_add_C 1⟩

private lemma poly_X_add_one_pow_natDegree (k : Type*) [Field k] (n : ℕ) :
    ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := by
  obtain ⟨hm, _, hd⟩ := poly_X_add_one_props k; rw [hm.natDegree_pow, hd, mul_one]

/-- In characteristic `2`, the partial coefficient sums `et1Gamma k n i` of `(X + 1)^n` equal the
coefficients of `(X + 1)^{n - 1}` (Lemma 4.11). -/
lemma et1Gamma_eq_coeff_pred (k : Type*) [Field k] [CharP k 2] {n : ℕ} (hn : 1 ≤ n)
    (i : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree) :
    et1Gamma k n i = ((Polynomial.X + 1 : k[X]) ^ (n - 1)).coeff i.val := by
  let f : k[X] := Polynomial.X + 1
  have hmul : f * f ^ (n - 1) = f ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hcoeff : ∀ j : ℕ, (f ^ (n - 1)).coeff j = ∑ l : Fin (j + 1), (f ^ n).coeff l.val := by
    intro j; induction j with
    | zero =>
      have hc := congrArg (fun p : k[X] ↦ p.coeff 0) hmul
      dsimp [f] at hc; simp [add_mul] at hc; simpa using hc
    | succ j ih =>
      have hc := congrArg (fun p : k[X] ↦ p.coeff (j + 1)) hmul; dsimp [f] at hc
      simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul] at hc
      have hsum : (∑ l : Fin (j + 2), (f ^ n).coeff l.val) =
          (∑ l : Fin (j + 1), (f ^ n).coeff l.val) + (f ^ n).coeff (j + 1) := by
        rw [Fin.sum_univ_castSucc (n := j + 1) (fun l : Fin (j + 2) ↦ (f ^ n).coeff l.val)]; rfl
      have hc' : (f ^ (n - 1)).coeff (j + 1) + (f ^ (n - 1)).coeff j = (f ^ n).coeff (j + 1) := by
        dsimp [f]; simpa [add_comm] using hc
      rw [hsum, ← ih, ← hc', add_comm ((f ^ (n - 1)).coeff j), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
  exact (hcoeff i.val).symm

/-- The top partial sum `γ_{n - 1}` of `(X + 1)^n` equals `1` in characteristic `2` (Lemma 4.11). -/
lemma et1Gamma_last (k : Type*) [Field k] [CharP k 2] {n : ℕ} (hn : 1 ≤ n) :
    et1Gamma k n ⟨n - 1, by rw [poly_X_add_one_pow_natDegree]; omega⟩ = 1 := by
  rw [et1Gamma_eq_coeff_pred k hn]
  simpa [poly_X_add_one_pow_natDegree k (n - 1)] using
    ((poly_X_add_one_props k).1.pow (n - 1)).coeff_natDegree

private lemma basis_apply_ne_zero {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    (B : Module.Basis ι k V) (i : ι) : B i ≠ 0 := fun h0 ↦ one_ne_zero <| by
  calc (1 : k) = B.repr (B i) i := by rw [B.repr_self, Finsupp.single_eq_same]
    _ = 0 := by rw [h0, map_zero, Finsupp.zero_apply]

private lemma mem_span_range_union_singleton {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Fintype ι] {v : ι → V} {w y : V}
    (hy : y ∈ Submodule.span k (Set.range v ∪ {w})) :
    ∃ (c : k) (μ : ι → k), y = c • w + ∑ i : ι, μ i • v i := by
  classical
  refine Submodule.span_induction (p := fun z _ ↦ ∃ (c : k) (μ : ι → k),
      z = c • w + ∑ i : ι, μ i • v i) ?_ ⟨0, 0, by simp⟩ ?_ ?_ hy
  · rintro _ (⟨i₀, rfl⟩ | rfl)
    · refine ⟨0, Pi.single i₀ 1, ?_⟩
      rw [zero_smul, zero_add, Finset.sum_eq_single i₀
        (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
    · exact ⟨1, 0, by simp⟩
  · rintro _ _ _ _ ⟨c₁, μ₁, rfl⟩ ⟨c₂, μ₂, rfl⟩
    exact ⟨c₁ + c₂, μ₁ + μ₂, by simp only [add_smul, Pi.add_apply, Finset.sum_add_distrib]; abel⟩
  · rintro r _ _ ⟨c, μ, rfl⟩
    exact ⟨r * c, r • μ, by simp only [mul_smul, smul_add, Finset.smul_sum, Pi.smul_apply,
      smul_eq_mul]⟩

private lemma smul_comm_kg {k G X : Type*} [Field k] [Group G] [AddCommGroup X] [Module k X]
    [Module k[G] X] [IsScalarTower k k[G] X] (g : k[G]) (r : k) (x : X) :
    g • (r • x) = r • (g • x) := by
  calc g • (r • x) = g • ((r • (1 : k[G])) • x) := by rw [smul_assoc, one_smul]
    _ = (g * (r • (1 : k[G]))) • x := by rw [← mul_smul]
    _ = (r • (g * 1)) • x := by rw [mul_smul_comm]
    _ = r • (g • x) := by rw [mul_one, smul_assoc]

private lemma smul_eq_zero_of_mem_span {k G N : Type*} [Field k] [Group G] [AddCommGroup N]
    [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] (g : k[G]) {S : Set N}
    (hS : ∀ s ∈ S, g • s = 0) {x : N} (hx : x ∈ Submodule.span k S) : g • x = 0 :=
  Submodule.span_induction (p := fun y _ ↦ g • y = 0) hS (smul_zero g)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [smul_comm_kg, h₁, smul_zero]) hx

private lemma smul_sum_eq_zero_of_forall {k G N ι : Type*} [Field k] [Group G] [Fintype ι]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (g : k[G]) {v : ι → N} (hv : ∀ i, g • v i = 0) (μ : ι → k) :
    g • ∑ i : ι, μ i • v i = 0 := by
  rw [Finset.smul_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_comm_kg, hv i, smul_zero]

private lemma smul_coeff_ne_zero_of_injective {k G A N : Type*} [Field k] [Group G]
    [AddCommGroup A] [Module k[G] A] [AddCommGroup N] [Module k N] [Module k[G] N]
    {φ : A →ₗ[k[G]] N} (hφ : Function.Injective φ) {v₀ : A} (hv₀ : v₀ ≠ 0)
    {c : k} {w : N} (hv : φ v₀ = c • w) : c ≠ 0 :=
  fun hc0 ↦ hv₀ (hφ (by rw [hv, hc0, zero_smul, map_zero]))

private lemma mem_range_and_ne_zero_of_map_eq_smul {k G A N : Type*} [Field k] [Group G]
    [AddCommGroup A] [Module k A] [Module k[G] A] [IsScalarTower k k[G] A]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    {φ : A →ₗ[k[G]] N} (hφ : Function.Injective φ) {v₀ : A} (hv₀ : v₀ ≠ 0)
    {c : k} (hc : c ≠ 0) {w : N} (hv : φ v₀ = c • w) : w ∈ LinearMap.range φ ∧ w ≠ 0 :=
  ⟨⟨c⁻¹ • v₀, by rw [LinearMap.map_smul_of_tower, hv, inv_smul_smul₀ hc]⟩,
    fun h0 ↦ hv₀ (hφ (by rw [hv, h0, smul_zero, map_zero]))⟩

private lemma mkQ_eq_zero_of_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} {x : M} (hx : x ∈ S) : S.mkQ x = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx

private lemma mkQ_mem_of_smul_add_sum_mem {k G N ι : Type*} [Field k] [Group G] [Fintype ι]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (S : Submodule k[G] N) {W : Submodule k (N ⧸ S)} {c : k} (hc : c ≠ 0) {u : N}
    {μ : ι → k} {v : ι → N} (huv : c • u + ∑ i : ι, μ i • v i ∈ S)
    (hv : ∀ i : ι, S.mkQ (v i) ∈ W) : S.mkQ u ∈ W := by
  have h0 : c • S.mkQ u + S.mkQ (∑ i, μ i • v i) = 0 := by
    rw [← S.mkQ.map_smul_of_tower, ← map_add]; exact mkQ_eq_zero_of_mem huv
  rw [← inv_smul_smul₀ hc (S.mkQ u), eq_neg_of_add_eq_zero_left h0, smul_neg, map_sum]
  exact W.neg_mem (W.smul_mem _
    (W.sum_mem fun i _ ↦ by rw [S.mkQ.map_smul_of_tower]; exact W.smul_mem _ (hv i)))

private lemma mem_of_partialSum_mem {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {W : Submodule k V} {b : ℕ} (f : (m : ℕ) → m < b → V)
    (hsum : ∀ (m : ℕ) (hm : m < b), (∑ r : Fin (m + 1), f r.val (by have := r.isLt; omega)) ∈ W) :
    ∀ (m : ℕ) (hm : m < b), f m hm ∈ W
  | 0, hm => by simpa using hsum 0 hm
  | m + 1, hm => by
    have h1 := hsum (m + 1) hm; rw [Fin.sum_univ_castSucc] at h1
    simpa using W.sub_mem h1 (hsum m (by omega))

private lemma quotient_range_equiv_of_uv {k G A N M ι₁ ι₂ κ₁ κ₂ : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂]
    [AddCommGroup A] [Module k A] [Module k[G] A] [IsScalarTower k k[G] A]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {φ : A →ₗ[k[G]] N} (hφ : Function.Injective φ)
    (BN : Module.Basis (ι₁ ⊕ ι₂) k N) (BM : Module.Basis (κ₁ ⊕ κ₂) k M)
    {uN : ι₁ → N} {vN : ι₂ → N}
    (hBNu : ∀ i, BN (Sum.inl i) = uN i) (hBNv : ∀ j, BN (Sum.inr j) = vN j)
    {uM : κ₁ → M} {vM : κ₂ → M}
    (hBMu : ∀ i, BM (Sum.inl i) = uM i) (hBMv : ∀ j, BM (Sum.inr j) = vM j)
    (liftU : κ₁ → N) (liftV : κ₂ → N)
    (haU : ∀ (i : κ₁) (f : M →ₗ[k] (N ⧸ LinearMap.range φ)),
      (∀ i', f (uM i') = (LinearMap.range φ).mkQ (liftU i')) →
      (∀ j', f (vM j') = (LinearMap.range φ).mkQ (liftV j')) →
      f (aGen k σ • uM i) = (LinearMap.range φ).mkQ (aGen k σ • liftU i))
    (hbU : ∀ (i : κ₁) (f : M →ₗ[k] (N ⧸ LinearMap.range φ)),
      (∀ i', f (uM i') = (LinearMap.range φ).mkQ (liftU i')) →
      (∀ j', f (vM j') = (LinearMap.range φ).mkQ (liftV j')) →
      f (bGen k τ • uM i) = (LinearMap.range φ).mkQ (bGen k τ • liftU i))
    (haMV : ∀ j, aGen k σ • vM j = 0) (hbMV : ∀ j, bGen k τ • vM j = 0)
    (haLV : ∀ j, aGen k σ • liftV j = 0) (hbLV : ∀ j, bGen k τ • liftV j = 0)
    (hspan : ∀ W : Submodule k (N ⧸ LinearMap.range φ),
      (∀ i, (LinearMap.range φ).mkQ (liftU i) ∈ W) →
      (∀ j, (LinearMap.range φ).mkQ (liftV j) ∈ W) →
      (∀ i, (LinearMap.range φ).mkQ (uN i) ∈ W) ∧
      (∀ j, (LinearMap.range φ).mkQ (vN j) ∈ W))
    (hdim : Module.finrank k M + Module.finrank k A = Module.finrank k N) :
    Nonempty ((N ⧸ LinearMap.range φ) ≃ₗ[k[G]] M) := by
  classical
  let _ : Fintype (κ₁ ⊕ κ₂) := Fintype.ofFinite _
  let p := (LinearMap.range φ).mkQ
  let imgU : κ₁ → N ⧸ LinearMap.range φ := fun i ↦ p (liftU i)
  let imgV : κ₂ → N ⧸ LinearMap.range φ := fun j ↦ p (liftV j)
  let f : M →ₗ[k] (N ⧸ LinearMap.range φ) := BM.constr k (Sum.elim imgU imgV)
  have hfu : ∀ i, f (uM i) = p (liftU i) := fun i ↦ by rw [← hBMu, BM.constr_basis, Sum.elim_inl]
  have hfv : ∀ j, f (vM j) = p (liftV j) := fun j ↦ by rw [← hBMv, BM.constr_basis, Sum.elim_inr]
  have haB : ∀ x, f (aGen k σ • BM x) = aGen k σ • Sum.elim imgU imgV x := fun
    | Sum.inl i => by rw [hBMu, haU i f hfu hfv, Sum.elim_inl]; exact p.map_smul _ _
    | Sum.inr j => by
      rw [hBMv, haMV, map_zero, Sum.elim_inr]; dsimp [imgV]; rw [← p.map_smul, haLV, map_zero]
  have hbB : ∀ x, f (bGen k τ • BM x) = bGen k τ • Sum.elim imgU imgV x := fun
    | Sum.inl i => by rw [hBMu, hbU i f hfu hfv, Sum.elim_inl]; exact p.map_smul _ _
    | Sum.inr j => by
      rw [hBMv, hbMV, map_zero, Sum.elim_inr]; dsimp [imgV]; rw [← p.map_smul, hbLV, map_zero]
  let ψ : M →ₗ[k[G]] (N ⧸ LinearMap.range φ) := linearMapKG_of_aGen_bGen k hσ hτ hστ f
    (fun m ↦ by
      rw [← BM.sum_repr m, map_sum, Finset.smul_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_comm_kg, f.map_smul, haB x, f.map_smul, BM.constr_basis, smul_comm_kg])
    (fun m ↦ by
      rw [← BM.sum_repr m, map_sum, Finset.smul_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_comm_kg, f.map_smul, hbB x, f.map_smul, BM.constr_basis, smul_comm_kg])
  let ψk : M →ₗ[k] (N ⧸ LinearMap.range φ) := ψ.restrictScalars k
  have huW : ∀ i, p (liftU i) ∈ LinearMap.range ψk := fun i ↦
    ⟨uM i, by change ψ (uM i) = p (liftU i); rw [linearMapKG_of_aGen_bGen_apply, hfu]⟩
  have hvW : ∀ j, p (liftV j) ∈ LinearMap.range ψk := fun j ↦
    ⟨vM j, by change ψ (vM j) = p (liftV j); rw [linearMapKG_of_aGen_bGen_apply, hfv]⟩
  obtain ⟨huN, hvN⟩ := hspan (LinearMap.range ψk) huW hvW
  let _ : FiniteDimensional k N := Module.Finite.of_basis BN
  let _ : FiniteDimensional k M := Module.Finite.of_basis BM
  let q : N →ₗ[k] (N ⧸ LinearMap.range φ) := p.restrictScalars k
  have hq_surj : Function.Surjective q := Submodule.mkQ_surjective _
  let _ : FiniteDimensional k (N ⧸ LinearMap.range φ) := Module.Finite.of_surjective q hq_surj
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine Submodule.span_induction (p := fun w _ ↦ q w ∈ LinearMap.range ψk) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) (BN.mem_span y)
    rintro _ ⟨i | j, rfl⟩
    · rw [hBNu]; exact huN i
    · rw [hBNv]; exact hvN j
  have hker_q : LinearMap.ker q = LinearMap.range (φ.restrictScalars k) := by
    ext x; simp only [LinearMap.mem_ker, q, p, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  have hr_q : Module.finrank k (LinearMap.range q) = Module.finrank k (N ⧸ LinearMap.range φ) := by
    rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top]
  have hk_q : Module.finrank k (LinearMap.ker q) = Module.finrank k A := by
    rw [hker_q, LinearMap.finrank_range_of_inj (f := φ.restrictScalars k) hφ]
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψk) (by omega)).mpr hψ_surj
  exact ⟨(LinearEquiv.ofBijective ψ ⟨hinj, hψ_surj⟩).symm⟩

end BasisAndQuotientHelpers

section RemarkESub

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

private lemma et_v0_ne_zero :
    ePolyV k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩ ≠ 0 := by
  rw [← ePolyBasis_inr k hσ hτ hστ Polynomial.monic_X 1]; exact basis_apply_ne_zero _ _

private lemma et1_v0_ne_zero :
    ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := 1)
      ⟨0, by rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one⟩ ≠ 0 := by
  rw [← ePolyBasis_inr k hσ hτ hστ (poly_X_add_one_props k).1 1]; exact basis_apply_ne_zero _ _

private lemma einf_v0_ne_zero : eInfV k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩ ≠ 0 := by
  rw [← eInfBasis_inr k hσ hτ hστ 1]; exact basis_apply_ne_zero _ _

private lemma not_injective_et_of_ker {N : Type*} [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N]
    (h : ∀ x ∈ kleinThreeKerSpace k σ τ N, aGen k σ • x = 0 ∨ (aGen k σ + bGen k τ) • x = 0) :
    ¬ ∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] N, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ N := Submodule.mem_sup_right <|
    LinearMap.mem_ker.mpr (by rw [bActionMap_apply, ← φ.map_smul, eMod_X_bGen_u, map_zero])
  have hv0 : φ v₀ = 0 := (h (φ u₀) hmem).elim
    (fun ha ↦ by rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm,
      φ.map_smul, ha])
    (fun hab ↦ by rw [show v₀ = (aGen k σ + bGen k τ) • u₀ by
      rw [add_smul, ePolyMod_aGen_u, eMod_X_bGen_u, add_zero], φ.map_smul, hab])
  exact et_v0_ne_zero k hσ hτ hστ (hφ (hv0.trans (map_zero φ).symm))

private lemma not_injective_et1_of_ker {N : Type*} [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N]
    (h : ∀ x ∈ kleinThreeKerSpace k σ τ N, aGen k σ • x = 0 ∨ bGen k τ • x = 0) :
    ¬ ∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] N, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
    rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ N := Submodule.mem_sup_left <|
    Submodule.mem_sup_right <| LinearMap.mem_ker.mpr <| by
      rw [abSumActionMap_apply, ← φ.map_smul, eMod_X_add_one_abSum_u, map_zero]
  have hv0 : φ v₀ = 0 := (h (φ u₀) hmem).elim
    (fun ha ↦ by rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm,
      φ.map_smul, ha])
    (fun hb ↦ by rw [show v₀ = bGen k τ • u₀ from (eMod_X_add_one_bGen_u k hσ hτ hστ).symm,
      φ.map_smul, hb])
  exact et1_v0_ne_zero k hσ hτ hστ (hφ (hv0.trans (map_zero φ).symm))

private lemma not_injective_einf_of_ker {N : Type*} [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N]
    (h : ∀ x ∈ kleinThreeKerSpace k σ τ N, bGen k τ • x = 0 ∨ (aGen k σ + bGen k τ) • x = 0) :
    ¬ ∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] N, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  let u₀ := eInfU k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  let v₀ := eInfV k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ N := Submodule.mem_sup_left <|
    Submodule.mem_sup_left <| LinearMap.mem_ker.mpr <| by
      rw [aActionMap_apply, ← φ.map_smul, eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, map_zero]
  have hv0 : φ v₀ = 0 := (h (φ u₀) hmem).elim
    (fun hb ↦ by rw [show v₀ = bGen k τ • u₀ from (eInfMod_bGen_u k hσ hτ hστ _).symm,
      φ.map_smul, hb])
    (fun hab ↦ by rw [show v₀ = (aGen k σ + bGen k τ) • u₀ by
      rw [add_smul, eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, eInfMod_bGen_u, zero_add],
      φ.map_smul, hab])
  exact einf_v0_ne_zero k hσ hτ hστ (hφ (hv0.trans (map_zero φ).symm))

private lemma et_kleinThreeKerSpace_bGen_zero (n : ℕ) :
    ∀ x ∈ kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ Polynomial.X n), bGen k τ • x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _; let B := ePolyBasis k hσ hτ hστ Polynomial.monic_X 0
    rw [← B.sum_repr x, Finset.sum_eq_zero fun s _ ↦ by
      rcases s with i | i <;> exact Fin.elim0 (Fin.cast (by simp) i), smul_zero]
  · rw [prop_etker k hσ hτ hστ hn]; intro x hx
    refine smul_eq_zero_of_mem_span (bGen k τ) ?_ hx
    rintro _ (⟨j, rfl⟩ | rfl)
    · exact ePolyMod_bGen_v k hσ hτ hστ j
    · have hm : 0 < ((Polynomial.X : k[X]) ^ n).natDegree := by
        rw [Polynomial.natDegree_X_pow]; exact hn
      rw [show (⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ :
            Fin ((Polynomial.X : k[X]) ^ n).natDegree) =
          ⟨((Polynomial.X : k[X]) ^ n).natDegree - 1, Nat.sub_lt hm zero_lt_one⟩ from
          Fin.ext (by simp), ePolyMod_bGen_u_last k hσ hτ hστ Polynomial.monic_X hm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [Polynomial.coeff_X_pow, (j.isLt.trans_eq (Polynomial.natDegree_X_pow n)).ne]

private lemma einf_kleinThreeKerSpace_aGen_zero (n : ℕ) :
    ∀ x ∈ kleinThreeKerSpace k σ τ (EInfMod k hσ hτ hστ n), aGen k σ • x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _; let B := eInfBasis k hσ hτ hστ 0
    rw [← B.sum_repr x, Finset.sum_eq_zero fun s _ ↦ by rcases s with i | i <;> exact Fin.elim0 i,
      smul_zero]
  · rw [prop_eiker k hσ hτ hστ hn]; intro x hx
    refine smul_eq_zero_of_mem_span (aGen k σ) ?_ hx
    rintro _ (⟨j, rfl⟩ | rfl)
    exacts [eInfMod_aGen_v k hσ hτ hστ j, eInfMod_aGen_u_zero k hσ hτ hστ hn]

private lemma et1_kleinThreeKerSpace_abSum_zero (n : ℕ) :
    ∀ x ∈ kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ (Polynomial.X + 1) n),
      (aGen k σ + bGen k τ) • x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _; let B := ePolyBasis k hσ hτ hστ (poly_X_add_one_props k).1 0
    rw [← B.sum_repr x, Finset.sum_eq_zero fun s _ ↦ by
      rcases s with i | i <;> exact Fin.elim0 (Fin.cast (by simp) i), smul_zero]
  · rw [prop_et1ker k hσ hτ hστ hn]; intro x hx
    refine smul_eq_zero_of_mem_span (aGen k σ + bGen k τ) ?_ hx
    rintro _ (⟨j, rfl⟩ | rfl)
    · rw [add_smul, ePolyMod_aGen_v, ePolyMod_bGen_v, add_zero]
    · have hd : ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := poly_X_add_one_pow_natDegree k n
      have hm : 0 < ((Polynomial.X + 1 : k[X]) ^ n).natDegree := by omega
      change (aGen k σ + bGen k τ) •
        (∑ i, et1Gamma k n i • ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i) = 0
      rw [add_smul, Finset.smul_sum, Finset.smul_sum]
      have ha : ∑ i, aGen k σ • (et1Gamma k n i •
          ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i) =
          ∑ i, et1Gamma k n i • ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm_kg, ePolyMod_aGen_u]
      have hb : ∑ i, bGen k τ • (et1Gamma k n i •
          ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i) =
          ∑ i, et1Gamma k n i • ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let eFin : Fin (m + 1) ≃ Fin ((Polynomial.X + 1 : k[X]) ^ (m + 1)).natDegree :=
          finCongr hd.symm
        rw [← eFin.sum_comp, ← eFin.sum_comp, Fin.sum_univ_castSucc, smul_comm_kg,
          show et1Gamma k (m + 1) (eFin (Fin.last m)) = 1 by
            rw [show eFin (Fin.last m) = ⟨m, by rw [poly_X_add_one_pow_natDegree]; omega⟩ from
              Fin.ext rfl]; exact et1Gamma_last k (n := m + 1) (by omega),
          one_smul, show eFin (Fin.last m) =
            ⟨((Polynomial.X + 1 : k[X]) ^ (m + 1)).natDegree - 1, Nat.sub_lt hm zero_lt_one⟩ from
            Fin.ext (by simp [eFin, hd]),
          ePolyMod_bGen_u_last k hσ hτ hστ (poly_X_add_one_props k).1 hm, ← eFin.sum_comp,
          show ∑ j : Fin m, bGen k τ • (et1Gamma k (m + 1) (eFin j.castSucc) •
              ePolyU k hσ hτ hστ (eFin j.castSucc)) =
            ∑ j : Fin m, et1Gamma k (m + 1) (eFin j.castSucc) • ePolyV k hσ hτ hστ (eFin j.succ)
          from Finset.sum_congr rfl fun j _ ↦ by
            have hj_lt : (eFin j.castSucc).val + 1 <
                ((Polynomial.X + 1 : k[X]) ^ (m + 1)).natDegree := by simp [eFin, hd]
            rw [smul_comm_kg,
              ePolyMod_bGen_u_lt k hσ hτ hστ (f := Polynomial.X + 1) (n := m + 1) hj_lt]
            exact congrArg (et1Gamma k (m + 1) (eFin j.castSucc) • ePolyV k hσ hτ hστ ·)
              (Fin.ext rfl),
          Fin.sum_univ_succ (n := m) (fun r : Fin (m + 1) ↦
            ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff (eFin r).val • ePolyV k hσ hτ hστ (eFin r)),
          Fin.sum_univ_succ (n := m) (fun r : Fin (m + 1) ↦
            et1Gamma k (m + 1) (eFin r) • ePolyV k hσ hτ hστ (eFin r)),
          show et1Gamma k (m + 1) (eFin 0) =
            ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff (eFin 0).val by
            change ∑ l : Fin 1, _ = _; rw [Fin.sum_univ_one]; rfl,
          add_comm (∑ j : Fin m, _), add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul]; congr 1; rw [add_comm]
        change (∑ l : Fin (j.val + 1), ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff l.val) +
            ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff (j.val + 1) =
          ∑ l : Fin (j.val + 2), ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff l.val
        rw [Fin.sum_univ_castSucc (n := j.val + 1)
          (fun l : Fin (j.val + 2) ↦ ((Polynomial.X + 1 : k[X]) ^ (m + 1)).coeff l.val)]; rfl
      rw [ha, hb, charTwo_add_self_smul k]

/-- **Remark 4.10 (`rem:Esub`)**: `E_t` cannot embed into `M_{2n+1}`. -/
theorem not_injective_et_mMod (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] MMod k hσ hτ hστ n, Function.Injective φ :=
  not_injective_et_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (aGen k σ) (by rintro _ ⟨j, rfl⟩; exact mMod_aGen_v k hσ hτ hστ j)
      (prop_mker k hσ hτ hστ n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_{t+1}` cannot embed into `M_{2n+1}`. -/
theorem not_injective_et1_mMod (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] MMod k hσ hτ hστ n,
      Function.Injective φ :=
  not_injective_et1_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (aGen k σ) (by rintro _ ⟨j, rfl⟩; exact mMod_aGen_v k hσ hτ hστ j)
      (prop_mker k hσ hτ hστ n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_∞` cannot embed into `M_{2n+1}`. -/
theorem not_injective_einf_mMod (n : ℕ) :
    ¬ ∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] MMod k hσ hτ hστ n, Function.Injective φ :=
  not_injective_einf_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (bGen k τ) (by rintro _ ⟨j, rfl⟩; exact mMod_bGen_v k hσ hτ hστ j)
      (prop_mker k hσ hτ hστ n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_t` cannot embed into `E_{f,n}` for monic irreducible
`f ∉ {X, X + 1}`. -/
theorem not_injective_et_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EPolyMod k hσ hτ hστ f n,
      Function.Injective φ :=
  not_injective_et_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (aGen k σ) (by rintro _ ⟨j, rfl⟩; exact ePolyMod_aGen_v k hσ hτ hστ j)
      (prop_efker k hσ hτ hστ hf hf_irr hfx hfx1 n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_{t+1}` cannot embed into `E_{f,n}` for monic irreducible
`f ∉ {X, X + 1}`. -/
theorem not_injective_et1_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EPolyMod k hσ hτ hστ f n,
      Function.Injective φ :=
  not_injective_et1_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (aGen k σ) (by rintro _ ⟨j, rfl⟩; exact ePolyMod_aGen_v k hσ hτ hστ j)
      (prop_efker k hσ hτ hστ hf hf_irr hfx hfx1 n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_∞` cannot embed into `E_{f,n}` for monic irreducible
`f ∉ {X, X + 1}`. -/
theorem not_injective_einf_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) (n : ℕ) :
    ¬ ∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EPolyMod k hσ hτ hστ f n,
      Function.Injective φ :=
  not_injective_einf_of_ker k hσ hτ hστ fun _ hx ↦ Or.inl <|
    smul_eq_zero_of_mem_span (bGen k τ) (by rintro _ ⟨j, rfl⟩; exact ePolyMod_bGen_v k hσ hτ hστ j)
      (prop_efker k hσ hτ hστ hf hf_irr hfx hfx1 n ▸ hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_∞` cannot embed into `E_{t,n}`. -/
theorem not_injective_einf_et (n : ℕ) :
    ¬ ∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X n,
      Function.Injective φ :=
  not_injective_einf_of_ker k hσ hτ hστ fun x hx ↦
    Or.inl (et_kleinThreeKerSpace_bGen_zero k hσ hτ hστ n x hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_{t+1}` cannot embed into `E_{t,n}`. -/
theorem not_injective_et1_et (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X n,
      Function.Injective φ :=
  not_injective_et1_of_ker k hσ hτ hστ fun x hx ↦
    Or.inr (et_kleinThreeKerSpace_bGen_zero k hσ hτ hστ n x hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_t` cannot embed into `E_{∞,n}`. -/
theorem not_injective_et_einf (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EInfMod k hσ hτ hστ n,
      Function.Injective φ :=
  not_injective_et_of_ker k hσ hτ hστ fun x hx ↦
    Or.inl (einf_kleinThreeKerSpace_aGen_zero k hσ hτ hστ n x hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_{t+1}` cannot embed into `E_{∞,n}`. -/
theorem not_injective_et1_einf (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EInfMod k hσ hτ hστ n,
      Function.Injective φ :=
  not_injective_et1_of_ker k hσ hτ hστ fun x hx ↦
    Or.inl (einf_kleinThreeKerSpace_aGen_zero k hσ hτ hστ n x hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_∞` cannot embed into `E_{(t+1),n}`. -/
theorem not_injective_einf_et1 (n : ℕ) :
    ¬ ∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) n,
      Function.Injective φ :=
  not_injective_einf_of_ker k hσ hτ hστ fun x hx ↦
    Or.inr (et1_kleinThreeKerSpace_abSum_zero k hσ hτ hστ n x hx)

/-- **Remark 4.10 (`rem:Esub`)**: `E_t` cannot embed into `E_{(t+1),n}`. -/
theorem not_injective_et_et1 (n : ℕ) :
    ¬ ∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) n,
      Function.Injective φ :=
  not_injective_et_of_ker k hσ hτ hστ fun x hx ↦
    Or.inr (et1_kleinThreeKerSpace_abSum_zero k hσ hτ hστ n x hx)

end RemarkESub

section EmbeddingImages

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- Image basis description for an injective `φ : E_t →ₗ[k[G]] E_{t,n}` (`n ≥ 1`, Lemma 4.11). -/
theorem et_injective_image_ePolyMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin ((Polynomial.X : k[X]) ^ n).natDegree → k), c ≠ 0 ∧
      φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) =
        c • ePolyU k hσ hτ hστ ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ +
          ∑ i, μ i • ePolyV k hσ hτ hστ i ∧
      φ (ePolyV k hσ hτ hστ ⟨0, by simp⟩) =
        c • ePolyV k hσ hτ hστ ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ := by
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ Polynomial.X n) :=
    Submodule.mem_sup_right <| LinearMap.mem_ker.mpr <| by
      rw [bActionMap_apply, ← φ.map_smul, eMod_X_bGen_u, map_zero]
  rw [prop_etker k hσ hτ hστ hn] at hmem
  obtain ⟨c, μ, hu⟩ := mem_span_range_union_singleton hmem
  have hv : φ v₀ = c • ePolyV k hσ hτ hστ ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ := by
    rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, ePolyMod_aGen_u,
      smul_sum_eq_zero_of_forall _ (ePolyMod_aGen_v k hσ hτ hστ) μ, add_zero]
  exact ⟨c, μ, smul_coeff_ne_zero_of_injective hφ (et_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_t →ₗ[k[G]] E_{t,n}` (`n ≥ 1`) contains the nonzero socle vector
`v_{n - 1}` in its image (Lemma 4.11, Section 4.C). -/
theorem et_injective_mem_range_ePolyMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X n)
    (hφ : Function.Injective φ) :
    ePolyV k hσ hτ hστ ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ ∈ LinearMap.range φ ∧
      ePolyV k hσ hτ hστ (f := Polynomial.X) (n := n)
        ⟨n - 1, by rw [Polynomial.natDegree_X_pow]; omega⟩ ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := et_injective_image_ePolyMod k hσ hτ hστ hn φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (et_v0_ne_zero k hσ hτ hστ) hc hv

/-- Image basis description for an injective `φ : E_∞ →ₗ[k[G]] E_{∞,n}` (`n ≥ 1`, Lemma 4.11). -/
theorem einf_injective_image_eInfMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EInfMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin n → k), c ≠ 0 ∧
      φ (eInfU k hσ hτ hστ ⟨0, zero_lt_one⟩) =
        c • eInfU k hσ hτ hστ ⟨0, hn⟩ + ∑ i, μ i • eInfV k hσ hτ hστ i ∧
      φ (eInfV k hσ hτ hστ ⟨0, zero_lt_one⟩) = c • eInfV k hσ hτ hστ ⟨0, hn⟩ := by
  let u₀ := eInfU k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  let v₀ := eInfV k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ (EInfMod k hσ hτ hστ n) :=
    Submodule.mem_sup_left <| Submodule.mem_sup_left <| LinearMap.mem_ker.mpr <| by
      rw [aActionMap_apply, ← φ.map_smul, eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, map_zero]
  rw [prop_eiker k hσ hτ hστ hn] at hmem
  obtain ⟨c, μ, hu⟩ := mem_span_range_union_singleton hmem
  have hv : φ v₀ = c • eInfV k hσ hτ hστ ⟨0, hn⟩ := by
    rw [show v₀ = bGen k τ • u₀ from (eInfMod_bGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, eInfMod_bGen_u,
      smul_sum_eq_zero_of_forall _ (eInfMod_bGen_v k hσ hτ hστ) μ, add_zero]
  exact ⟨c, μ, smul_coeff_ne_zero_of_injective hφ (einf_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_∞ →ₗ[k[G]] E_{∞,n}` (`n ≥ 1`) contains the nonzero socle vector `v_0`
in its image (Lemma 4.11, Section 4.C). -/
theorem einf_injective_mem_range_eInfMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EInfMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    eInfV k hσ hτ hστ ⟨0, hn⟩ ∈ LinearMap.range φ ∧
      eInfV k hσ hτ hστ (n := n) ⟨0, hn⟩ ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := einf_injective_image_eInfMod k hσ hτ hστ hn φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (einf_v0_ne_zero k hσ hτ hστ) hc hv

/-- Image basis description for an injective `φ : E_{t+1} →ₗ[k[G]] E_{(t+1),n}` (`n ≥ 1`,
Lemma 4.11). -/
theorem et1_injective_image_ePolyMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree → k), c ≠ 0 ∧
      φ (ePolyU k hσ hτ hστ ⟨0, by rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one⟩) =
        c • (∑ i, et1Gamma k n i • ePolyU k hσ hτ hστ i) +
          ∑ i, μ i • ePolyV k hσ hτ hστ i ∧
      φ (ePolyV k hσ hτ hστ ⟨0, by rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one⟩) =
        c • ∑ i, et1Gamma k n i • ePolyV k hσ hτ hστ i := by
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
    rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  have hmem : φ u₀ ∈ kleinThreeKerSpace k σ τ (EPolyMod k hσ hτ hστ (Polynomial.X + 1) n) :=
    Submodule.mem_sup_left <| Submodule.mem_sup_right <| LinearMap.mem_ker.mpr <| by
      rw [abSumActionMap_apply, ← φ.map_smul, eMod_X_add_one_abSum_u, map_zero]
  rw [prop_et1ker k hσ hτ hστ hn] at hmem
  obtain ⟨c, μ, hu⟩ := mem_span_range_union_singleton hmem
  have hv : φ v₀ = c • ∑ i, et1Gamma k n i • ePolyV k hσ hτ hστ i := by
    rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, smul_sum_eq_zero_of_forall _ (ePolyMod_aGen_v k hσ hτ hστ) μ,
      add_zero, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm_kg, ePolyMod_aGen_u]; rfl
  exact ⟨c, μ, smul_coeff_ne_zero_of_injective hφ (et1_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_{t+1} →ₗ[k[G]] E_{(t+1),n}` (`n ≥ 1`) contains the nonzero socle vector
`∑_i γ_i v_i` in its image (Lemma 4.11, Section 4.C). -/
theorem et1_injective_mem_range_ePolyMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) n)
    (hφ : Function.Injective φ) :
    (∑ i, et1Gamma k n i •
      ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i) ∈ LinearMap.range φ ∧
      (∑ i, et1Gamma k n i •
        ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := n) i) ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := et1_injective_image_ePolyMod k hσ hτ hστ hn φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (et1_v0_ne_zero k hσ hτ hστ) hc hv

private lemma wBasis_decomp_exists (n : ℕ) (x : WMod k hσ hτ hστ n) :
    ∃ (α : Fin (n + 1) → k) (μ : Fin n → k),
      x = (∑ i, α i • wU k hσ hτ hστ i) + ∑ j, μ j • wV k hσ hτ hστ j := by
  let B := wBasis k hσ hτ hστ n
  refine ⟨fun i ↦ B.repr x (Sum.inl i), fun j ↦ B.repr x (Sum.inr j), ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [Fintype.sum_sum_type]; simp only [B, wBasis_inl, wBasis_inr]

private lemma wBasis_sum_v_eq_zero {n : ℕ} (α : Fin n → k)
    (h : ∑ j : Fin n, α j • wV k hσ hτ hστ j = 0) (j : Fin n) : α j = 0 := by
  let B := wBasis k hσ hτ hστ n
  have hc := congrArg (B.coord (Sum.inr j)) h; rw [map_zero, map_sum] at hc
  rw [Finset.sum_eq_single j (fun r _ hr ↦ by
      rw [map_smul, ← wBasis_inr, B.coord_apply, B.repr_self,
        Finsupp.single_eq_of_ne (Sum.inr_injective.ne hr.symm), smul_zero])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hc
  simpa [B, ← wBasis_inr, Module.Basis.coord_apply] using hc

private lemma wMod_aGen_sum_u (n : ℕ) (α : Fin (n + 1) → k) :
    aGen k σ • ∑ i : Fin (n + 1), α i • wU k hσ hτ hστ i =
      ∑ j : Fin n, α j.succ • wV k hσ hτ hστ j := by
  rw [Finset.smul_sum, Fin.sum_univ_succ, smul_comm_kg, wMod_aGen_u_zero, smul_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm_kg, wMod_aGen_u_succ]

private lemma wMod_bGen_sum_u (n : ℕ) (α : Fin (n + 1) → k) :
    bGen k τ • ∑ i : Fin (n + 1), α i • wU k hσ hτ hστ i =
      ∑ j : Fin n, α j.castSucc • wV k hσ hτ hστ j := by
  rw [Finset.smul_sum, Fin.sum_univ_castSucc, smul_comm_kg, wMod_bGen_u_last, smul_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm_kg, wMod_bGen_u_castSucc]

/-- Image basis description for an injective `φ : E_t →ₗ[k[G]] W_{2n+1}` (`n ≥ 1`, Lemma 4.12). -/
theorem et_injective_image_wMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin n → k), c ≠ 0 ∧
      φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) =
        c • wU k hσ hτ hστ (Fin.last n) + ∑ j, μ j • wV k hσ hτ hστ j ∧
      φ (ePolyV k hσ hτ hστ ⟨0, by simp⟩) = c • wV k hσ hτ hστ ⟨n - 1, by omega⟩ := by
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X) (n := 1) ⟨0, by simp⟩
  obtain ⟨α, μ, hdec⟩ := wBasis_decomp_exists k hσ hτ hστ n (φ u₀)
  have hb0 : bGen k τ • φ u₀ = 0 := by rw [← φ.map_smul, eMod_X_bGen_u, map_zero]
  rw [hdec, smul_add, wMod_bGen_sum_u, smul_sum_eq_zero_of_forall _ (wMod_bGen_v k hσ hτ hστ) μ,
    add_zero] at hb0
  have hα := wBasis_sum_v_eq_zero k hσ hτ hστ _ hb0
  have hu : φ u₀ = α (Fin.last n) • wU k hσ hτ hστ (Fin.last n) + ∑ j, μ j • wV k hσ hτ hστ j := by
    rw [hdec, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦ by rw [hα j, zero_smul], zero_add]
  have hv : φ v₀ = α (Fin.last n) • wV k hσ hτ hστ ⟨n - 1, by omega⟩ := by
    rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, show (Fin.last n : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ
        from Fin.ext (by simp; omega), wMod_aGen_u_succ,
      smul_sum_eq_zero_of_forall _ (wMod_aGen_v k hσ hτ hστ) μ, add_zero]
  exact ⟨α (Fin.last n), μ,
    smul_coeff_ne_zero_of_injective hφ (et_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_t →ₗ[k[G]] W_{2n+1}` (`n ≥ 1`) contains the nonzero socle vector `wV (n-1)`
in its image (Lemma 4.12, Section 4.C). -/
theorem et_injective_mem_range_wMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    wV k hσ hτ hστ ⟨n - 1, by omega⟩ ∈ LinearMap.range φ ∧
      wV k hσ hτ hστ (n := n) ⟨n - 1, by omega⟩ ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := et_injective_image_wMod k hσ hτ hστ hn φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (et_v0_ne_zero k hσ hτ hστ) hc hv

/-- Image basis description for an injective `φ : E_∞ →ₗ[k[G]] W_{2n+1}` (`n ≥ 1`, Lemma 4.12). -/
theorem einf_injective_image_wMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin n → k), c ≠ 0 ∧
      φ (eInfU k hσ hτ hστ ⟨0, zero_lt_one⟩) =
        c • wU k hσ hτ hστ 0 + ∑ j, μ j • wV k hσ hτ hστ j ∧
      φ (eInfV k hσ hτ hστ ⟨0, zero_lt_one⟩) = c • wV k hσ hτ hστ ⟨0, hn⟩ := by
  let u₀ := eInfU k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  let v₀ := eInfV k hσ hτ hστ (n := 1) ⟨0, zero_lt_one⟩
  obtain ⟨α, μ, hdec⟩ := wBasis_decomp_exists k hσ hτ hστ n (φ u₀)
  have ha0 : aGen k σ • φ u₀ = 0 := by
    rw [← φ.map_smul, eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, map_zero]
  rw [hdec, smul_add, wMod_aGen_sum_u, smul_sum_eq_zero_of_forall _ (wMod_aGen_v k hσ hτ hστ) μ,
    add_zero] at ha0
  have hα := wBasis_sum_v_eq_zero k hσ hτ hστ _ ha0
  have hu : φ u₀ = α 0 • wU k hσ hτ hστ 0 + ∑ j, μ j • wV k hσ hτ hστ j := by
    rw [hdec, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by rw [hα j, zero_smul], add_zero]
  have hv : φ v₀ = α 0 • wV k hσ hτ hστ ⟨0, hn⟩ := by
    rw [show v₀ = bGen k τ • u₀ from (eInfMod_bGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, show (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc from rfl,
      wMod_bGen_u_castSucc, smul_sum_eq_zero_of_forall _ (wMod_bGen_v k hσ hτ hστ) μ, add_zero]
  exact ⟨α 0, μ, smul_coeff_ne_zero_of_injective hφ (einf_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_∞ →ₗ[k[G]] W_{2n+1}` (`n ≥ 1`) contains the nonzero socle vector `wV 0`
in its image (Lemma 4.12, Section 4.C). -/
theorem einf_injective_mem_range_wMod {n : ℕ} (hn : 1 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    wV k hσ hτ hστ ⟨0, hn⟩ ∈ LinearMap.range φ ∧
      wV k hσ hτ hστ (n := n) ⟨0, hn⟩ ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := einf_injective_image_wMod k hσ hτ hστ hn φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (einf_v0_ne_zero k hσ hτ hστ) hc hv

/-- Image basis description for an injective `φ : E_{t+1} →ₗ[k[G]] W_{2n+1}` (note injectivity
automatically forces `n ≥ 1`; Lemma 4.12). -/
theorem et1_injective_image_wMod {n : ℕ}
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    ∃ (c : k) (μ : Fin n → k), c ≠ 0 ∧
      φ (ePolyU k hσ hτ hστ ⟨0, by rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one⟩) =
        c • (∑ i : Fin (n + 1), wU k hσ hτ hστ i) + ∑ j : Fin n, μ j • wV k hσ hτ hστ j ∧
      φ (ePolyV k hσ hτ hστ ⟨0, by rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one⟩) =
        c • ∑ j : Fin n, wV k hσ hτ hστ j := by
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
    rw [poly_X_add_one_pow_natDegree]; exact zero_lt_one
  let u₀ := ePolyU k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  let v₀ := ePolyV k hσ hτ hστ (f := Polynomial.X + 1) (n := 1) ⟨0, h0⟩
  obtain ⟨α, μ, hdec⟩ := wBasis_decomp_exists k hσ hτ hστ n (φ u₀)
  have hab0 : (aGen k σ + bGen k τ) • φ u₀ = 0 := by
    rw [← φ.map_smul, eMod_X_add_one_abSum_u, map_zero]
  rw [add_smul, hdec, smul_add, smul_add, wMod_aGen_sum_u, wMod_bGen_sum_u,
    smul_sum_eq_zero_of_forall _ (wMod_aGen_v k hσ hτ hστ) μ,
    smul_sum_eq_zero_of_forall _ (wMod_bGen_v k hσ hτ hστ) μ,
    add_zero, add_zero, ← Finset.sum_add_distrib] at hab0
  have hstep : ∀ j : Fin n, α j.succ = α j.castSucc := fun j ↦ by
    have hj := wBasis_sum_v_eq_zero k hσ hτ hστ (fun r ↦ α r.succ + α r.castSucc)
      (by simpa [add_smul] using hab0) j
    rw [← add_zero (α j.succ), ← CharTwo.add_self_eq_zero (α j.castSucc), ← add_assoc, hj, zero_add]
  have hconst : ∀ (m : ℕ) (hm : m < n + 1), α ⟨m, hm⟩ = α 0 := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; exact (hstep ⟨m, by omega⟩).trans (ih (by omega))
  have hu : φ u₀ = α 0 • (∑ i : Fin (n + 1), wU k hσ hτ hστ i) +
      ∑ j : Fin n, μ j • wV k hσ hτ hστ j := by
    rw [hdec, Finset.smul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i.val i.isLt]
  have hv : φ v₀ = α 0 • ∑ j : Fin n, wV k hσ hτ hστ j := by
    rw [show v₀ = aGen k σ • u₀ from (ePolyMod_aGen_u k hσ hτ hστ _).symm, φ.map_smul, hu,
      smul_add, smul_comm_kg, smul_sum_eq_zero_of_forall _ (wMod_aGen_v k hσ hτ hστ) μ, add_zero]
    exact congrArg (α 0 • ·) (by simpa [one_smul] using wMod_aGen_sum_u k hσ hτ hστ n fun _ ↦ 1)
  exact ⟨α 0, μ, smul_coeff_ne_zero_of_injective hφ (et1_v0_ne_zero k hσ hτ hστ) hv, hu, hv⟩

/-- Any injective `φ : E_{t+1} →ₗ[k[G]] W_{2n+1}` contains the nonzero socle vector `∑_j wV j`
in its image (Lemma 4.12, Section 4.C). -/
theorem et1_injective_mem_range_wMod {n : ℕ}
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    (∑ j : Fin n, wV k hσ hτ hστ j) ∈ LinearMap.range φ ∧
      (∑ j : Fin n, wV k hσ hτ hστ j) ≠ 0 := by
  obtain ⟨c, _, hc, _, hv⟩ := et1_injective_image_wMod k hσ hτ hστ φ hφ
  exact mem_range_and_ne_zero_of_map_eq_smul hφ (et1_v0_ne_zero k hσ hτ hστ) hc hv

end EmbeddingImages

section CokernelLemmas

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

private lemma coker_degOne_ePolyMod {A : Type*} [AddCommGroup A] [Module k A] [Module k[G] A]
    [IsScalarTower k k[G] A] {f : k[X]} (hf : f.Monic) (hfd : f.natDegree = 1)
    {n : ℕ} (hn : 2 ≤ n) (hdimA : Module.finrank k A = 2)
    {φ : A →ₗ[k[G]] EPolyMod k hσ hτ hστ f n} (hφ : Function.Injective φ)
    (hvL_eq : (LinearMap.range φ).mkQ
        (ePolyV k hσ hτ hστ ⟨n - 1, by rw [hf.natDegree_pow, hfd, mul_one]; omega⟩) =
      ∑ r : Fin (f ^ (n - 1)).natDegree, (f ^ (n - 1)).coeff r.val •
        (LinearMap.range φ).mkQ (ePolyV k hσ hτ hστ
          ⟨r.val, by have hr := r.isLt; simp only [hf.natDegree_pow, hfd, mul_one] at hr ⊢; omega⟩))
    (huL_mem : ∀ W : Submodule k (EPolyMod k hσ hτ hστ f n ⧸ LinearMap.range φ),
      (∀ r : Fin (f ^ (n - 1)).natDegree, (LinearMap.range φ).mkQ (ePolyU k hσ hτ hστ
        ⟨r.val, by
          have hr := r.isLt; simp only [hf.natDegree_pow, hfd, mul_one] at hr ⊢; omega⟩) ∈ W) →
      (∀ j : Fin (f ^ n).natDegree, (LinearMap.range φ).mkQ (ePolyV k hσ hτ hστ j) ∈ W) →
      (LinearMap.range φ).mkQ
        (ePolyU k hσ hτ hστ ⟨n - 1, by rw [hf.natDegree_pow, hfd, mul_one]; omega⟩) ∈ W) :
    Nonempty ((EPolyMod k hσ hτ hστ f n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      EPolyMod k hσ hτ hστ f (n - 1)) := by
  have hd₁ : (f ^ (n - 1)).natDegree = n - 1 := by rw [hf.natDegree_pow, hfd, mul_one]
  have hd₂ : (f ^ n).natDegree = n := by rw [hf.natDegree_pow, hfd, mul_one]
  let castIdx : Fin (f ^ (n - 1)).natDegree → Fin (f ^ n).natDegree :=
    fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
  let lastIdx : Fin (f ^ n).natDegree := ⟨n - 1, by omega⟩
  refine quotient_range_equiv_of_uv hσ hτ hστ hφ
    (ePolyBasis k hσ hτ hστ hf n) (ePolyBasis k hσ hτ hστ hf (n - 1))
    (ePolyBasis_inl k hσ hτ hστ hf n) (ePolyBasis_inr k hσ hτ hστ hf n)
    (ePolyBasis_inl k hσ hτ hστ hf (n - 1)) (ePolyBasis_inr k hσ hτ hστ hf (n - 1))
    (fun i ↦ ePolyU k hσ hτ hστ (castIdx i)) (fun i ↦ ePolyV k hσ hτ hστ (castIdx i))
    (fun i g _ hgv ↦ by rw [ePolyMod_aGen_u, hgv, ePolyMod_aGen_u])
    (fun i g _ hgv ↦ by
      by_cases hi : i.val + 1 < (f ^ (n - 1)).natDegree
      · rw [ePolyMod_bGen_u_lt k hσ hτ hστ (f := f) (n := n - 1) hi, hgv,
          ePolyMod_bGen_u_lt k hσ hτ hστ (f := f) (n := n) (by dsimp [castIdx]; omega)]
      · have hm1 : 0 < (f ^ (n - 1)).natDegree := by omega
        let iL : Fin (f ^ (n - 1)).natDegree :=
          ⟨(f ^ (n - 1)).natDegree - 1, Nat.sub_lt hm1 zero_lt_one⟩
        have hc_lt : (castIdx iL).val + 1 < (f ^ n).natDegree := by dsimp [castIdx, iL]; omega
        rw [show i = iL from Fin.ext (by have := i.isLt; dsimp [iL]; omega),
          ePolyMod_bGen_u_last k hσ hτ hστ hf hm1, map_sum,
          ePolyMod_bGen_u_lt k hσ hτ hστ (f := f) (n := n) hc_lt,
          show (⟨(castIdx iL).val + 1, hc_lt⟩ : Fin (f ^ n).natDegree) = lastIdx from
            Fin.ext (by dsimp [castIdx, iL, lastIdx]; omega)]
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [g.map_smul, hgv]).trans hvL_eq.symm)
    (ePolyMod_aGen_v k hσ hτ hστ) (ePolyMod_bGen_v k hσ hτ hστ)
    (fun _ ↦ ePolyMod_aGen_v k hσ hτ hστ _) (fun _ ↦ ePolyMod_bGen_v k hσ hτ hστ _)
    (fun W huW hvW ↦ by
      have hvN : ∀ j : Fin (f ^ n).natDegree,
          (LinearMap.range φ).mkQ (ePolyV k hσ hτ hστ j) ∈ W := fun j ↦ by
        by_cases hj : j.val < n - 1
        · exact hvW ⟨j.val, by omega⟩
        · rw [show j = lastIdx from Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega), hvL_eq]
          exact W.sum_mem fun r _ ↦ W.smul_mem _ (hvW r)
      refine ⟨fun i ↦ ?_, hvN⟩
      by_cases hi : i.val < n - 1
      · exact huW ⟨i.val, by omega⟩
      · rw [show i = lastIdx from Fin.ext (by have := i.isLt; dsimp [lastIdx]; omega)]
        exact huL_mem W huW hvN)
    (by
      rw [ePolyMod_finrank k hσ hτ hστ hf (n - 1), ePolyMod_finrank k hσ hτ hστ hf n, hfd, hdimA]
      omega)

/-- **Lemma 4.11 (`lem:cokerE`, `f = t`)**: for `n ≥ 2` and injective
`φ : E_t →ₗ[k[G]] E_{t,n}`, we have `E_{t,n} / im(φ) ≃ E_{t,n-1}`. -/
theorem coker_et_ePolyMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X n)
    (hφ : Function.Injective φ) :
    Nonempty ((EPolyMod k hσ hτ hστ Polynomial.X n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      EPolyMod k hσ hτ hστ Polynomial.X (n - 1)) :=
  coker_degOne_ePolyMod k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X hn
    (by rw [ePolyMod_finrank k hσ hτ hστ Polynomial.monic_X 1, Polynomial.natDegree_X]) hφ
    (by
      rw [mkQ_eq_zero_of_mem (et_injective_mem_range_ePolyMod k hσ hτ hστ (by omega) φ hφ).1]
      refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      have hr : r.val < n - 1 := r.isLt.trans_eq (Polynomial.natDegree_X_pow _)
      simp [Polynomial.coeff_X_pow, hr.ne])
    (fun _ _ hvN ↦ by
      obtain ⟨c, μ, hc, hu, -⟩ := et_injective_image_ePolyMod k hσ hτ hστ (by omega) φ hφ
      exact mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN)

/-- **Lemma 4.11 (`lem:cokerE`, `f = ∞`)**: for `n ≥ 2` and injective
`φ : E_∞ →ₗ[k[G]] E_{∞,n}`, we have `E_{∞,n} / im(φ) ≃ E_{∞,n-1}`. -/
theorem coker_einf_eInfMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] EInfMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    Nonempty ((EInfMod k hσ hτ hστ n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      EInfMod k hσ hτ hστ (n - 1)) := by
  let shiftIdx : Fin (n - 1) → Fin n := fun i ↦ ⟨i.val + 1, by omega⟩
  have hv0_mk : (LinearMap.range φ).mkQ (eInfV k hσ hτ hστ ⟨0, by omega⟩) = 0 :=
    mkQ_eq_zero_of_mem (einf_injective_mem_range_eInfMod k hσ hτ hστ (by omega) φ hφ).1
  refine quotient_range_equiv_of_uv hσ hτ hστ hφ
    (eInfBasis k hσ hτ hστ n) (eInfBasis k hσ hτ hστ (n - 1))
    (eInfBasis_inl k hσ hτ hστ n) (eInfBasis_inr k hσ hτ hστ n)
    (eInfBasis_inl k hσ hτ hστ (n - 1)) (eInfBasis_inr k hσ hτ hστ (n - 1))
    (fun i ↦ eInfU k hσ hτ hστ (shiftIdx i)) (fun i ↦ eInfV k hσ hτ hστ (shiftIdx i))
    (fun i f _ hfv ↦ by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, eInfMod_aGen_u_zero k hσ hτ hστ (by omega),
          map_zero, show shiftIdx ⟨0, by omega⟩ = ⟨0 + 1, by omega⟩ from rfl,
          eInfMod_aGen_u_succ, hv0_mk]
      · rw [show i = ⟨(i.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
          eInfMod_aGen_u_succ, hfv,
          show shiftIdx ⟨(i.val - 1) + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ from
            Fin.ext (by dsimp [shiftIdx]; omega), eInfMod_aGen_u_succ]
        exact congrArg ((LinearMap.range φ).mkQ ∘ eInfV k hσ hτ hστ)
          (Fin.ext (by dsimp [shiftIdx]; omega)))
    (fun i f _ hfv ↦ by rw [eInfMod_bGen_u, hfv, eInfMod_bGen_u])
    (eInfMod_aGen_v k hσ hτ hστ) (eInfMod_bGen_v k hσ hτ hστ)
    (fun _ ↦ eInfMod_aGen_v k hσ hτ hστ _) (fun _ ↦ eInfMod_bGen_v k hσ hτ hστ _)
    (fun W huW hvW ↦ by
      have hvN : ∀ j : Fin n, (LinearMap.range φ).mkQ (eInfV k hσ hτ hστ j) ∈ W := fun j ↦ by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hv0_mk]; exact W.zero_mem
        · rw [show j = shiftIdx ⟨j.val - 1, by omega⟩ from Fin.ext (by dsimp [shiftIdx]; omega)]
          exact hvW _
      refine ⟨fun i ↦ ?_, hvN⟩
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        obtain ⟨c, μ, hc, hu, -⟩ := einf_injective_image_eInfMod k hσ hτ hστ (by omega) φ hφ
        exact mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN
      · rw [show i = shiftIdx ⟨i.val - 1, by omega⟩ from Fin.ext (by dsimp [shiftIdx]; omega)]
        exact huW _)
    (by rw [eInfMod_finrank, eInfMod_finrank, eInfMod_finrank]; omega)

/-- **Lemma 4.11 (`lem:cokerE`, `f = t + 1`)**: for `n ≥ 2` and injective
`φ : E_{t+1} →ₗ[k[G]] E_{(t+1),n}`, we have `E_{(t+1),n} / im(φ) ≃ E_{(t+1),n-1}`. -/
theorem coker_et1_ePolyMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) n)
    (hφ : Function.Injective φ) :
    Nonempty ((EPolyMod k hσ hτ hστ (Polynomial.X + 1) n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      EPolyMod k hσ hτ hστ (Polynomial.X + 1) (n - 1)) := by
  obtain ⟨hf, _, hfd⟩ := poly_X_add_one_props k
  have hd₁ : ((Polynomial.X + 1 : k[X]) ^ (n - 1)).natDegree = n - 1 :=
    poly_X_add_one_pow_natDegree k (n - 1)
  have hd₂ : ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := poly_X_add_one_pow_natDegree k n
  let p := (LinearMap.range φ).mkQ
  let castIdx : Fin ((Polynomial.X + 1 : k[X]) ^ (n - 1)).natDegree →
      Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
  let lastIdx : Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree := ⟨n - 1, by omega⟩
  let eFin : Fin ((n - 1) + 1) ≃ Fin ((Polynomial.X + 1 : k[X]) ^ n).natDegree :=
    finCongr (by omega)
  refine coker_degOne_ePolyMod k hσ hτ hστ hf hfd hn
    (by rw [ePolyMod_finrank k hσ hτ hστ hf 1, hfd]) hφ ?_ (fun W huW hvN ↦ ?_)
  · have hvSum_mk : p (∑ r, et1Gamma k n r • ePolyV k hσ hτ hστ r) = 0 :=
      mkQ_eq_zero_of_mem (et1_injective_mem_range_ePolyMod k hσ hτ hστ (by omega) φ hφ).1
    have hsplit : (∑ r, et1Gamma k n r • p (ePolyV k hσ hτ hστ r)) =
        (∑ r, ((Polynomial.X + 1 : k[X]) ^ (n - 1)).coeff r.val •
          p (ePolyV k hσ hτ hστ (castIdx r))) + p (ePolyV k hσ hτ hστ lastIdx) := by
      rw [← eFin.sum_comp, Fin.sum_univ_castSucc,
        show eFin (Fin.last (n - 1)) = lastIdx from Fin.ext rfl,
        show et1Gamma k n lastIdx = 1 from et1Gamma_last k (by omega), one_smul]
      congr 1; refine Fintype.sum_equiv (finCongr hd₁.symm) _ _ fun r ↦ ?_
      rw [show eFin r.castSucc = castIdx (finCongr hd₁.symm r) from Fin.ext rfl,
        et1Gamma_eq_coeff_pred k (by omega)]
    have h0 : (∑ r, ((Polynomial.X + 1 : k[X]) ^ (n - 1)).coeff r.val •
        p (ePolyV k hσ hτ hστ (castIdx r))) + p (ePolyV k hσ hτ hστ lastIdx) = 0 := by
      rw [← hsplit, ← Finset.sum_congr rfl fun r _ ↦
        p.map_smul_of_tower (et1Gamma k n r) _, ← map_sum, hvSum_mk]
    let S := ∑ r, ((Polynomial.X + 1 : k[X]) ^ (n - 1)).coeff r.val •
      p (ePolyV k hσ hτ hστ (castIdx r))
    calc p (ePolyV k hσ hτ hστ lastIdx)
        = (S + S) + p (ePolyV k hσ hτ hστ lastIdx) := by rw [charTwo_add_self_smul k S, zero_add]
      _ = S + (S + p (ePolyV k hσ hτ hστ lastIdx)) := add_assoc _ _ _
      _ = S := by rw [h0, add_zero]
  · obtain ⟨c, μ, hc, hu, -⟩ := et1_injective_image_ePolyMod k hσ hτ hστ (by omega) φ hφ
    have huSum_mem := mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN
    rw [map_sum] at huSum_mem
    have hsplitU : (∑ r, p (et1Gamma k n r • ePolyU k hσ hτ hστ r)) =
        (∑ r, et1Gamma k n (castIdx r) • p (ePolyU k hσ hτ hστ (castIdx r))) +
          p (ePolyU k hσ hτ hστ lastIdx) := by
      rw [← eFin.sum_comp, Fin.sum_univ_castSucc,
        show eFin (Fin.last (n - 1)) = lastIdx from Fin.ext rfl,
        show et1Gamma k n lastIdx = 1 from et1Gamma_last k (by omega), one_smul]
      congr 1; refine Fintype.sum_equiv (finCongr hd₁.symm) _ _ fun r ↦ ?_
      rw [show eFin r.castSucc = castIdx (finCongr hd₁.symm r) from Fin.ext rfl]
      exact p.map_smul_of_tower (et1Gamma k n _) _
    have hsub := W.sub_mem huSum_mem
      (W.sum_mem (t := Finset.univ) fun r _ ↦ W.smul_mem (et1Gamma k n (castIdx r)) (huW r))
    rwa [hsplitU, add_sub_cancel_left] at hsub

/-- **Lemma 4.12 (`lem:cokerW`, `E_t` case)**: for `n ≥ 2` and injective
`φ : E_t →ₗ[k[G]] W_{2n+1}`, we have `W_{2n+1} / im(φ) ≃ W_{2n-1}`. -/
theorem coker_et_wMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    Nonempty ((WMod k hσ hτ hστ n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      WMod k hσ hτ hστ (n - 1)) := by
  have hvL_mk : (LinearMap.range φ).mkQ (wV k hσ hτ hστ ⟨n - 1, by omega⟩) = 0 :=
    mkQ_eq_zero_of_mem (et_injective_mem_range_wMod k hσ hτ hστ (by omega) φ hφ).1
  refine quotient_range_equiv_of_uv hσ hτ hστ hφ
    (wBasis k hσ hτ hστ n) (wBasis k hσ hτ hστ (n - 1))
    (wBasis_inl k hσ hτ hστ n) (wBasis_inr k hσ hτ hστ n)
    (wBasis_inl k hσ hτ hστ (n - 1)) (wBasis_inr k hσ hτ hστ (n - 1))
    (fun i ↦ wU k hσ hτ hστ ⟨i.val, by omega⟩) (fun j ↦ wV k hσ hτ hστ ⟨j.val, by omega⟩)
    (fun i f _ hfv ↦ Fin.cases
      (by rw [wMod_aGen_u_zero, map_zero,
            show (⟨(0 : Fin ((n - 1) + 1)).val, _⟩ : Fin (n + 1)) = 0 from rfl,
            wMod_aGen_u_zero, map_zero])
      (fun j ↦ by
        rw [wMod_aGen_u_succ, hfv,
          show (⟨(j.succ).val, _⟩ : Fin (n + 1)) = (⟨j.val, by omega⟩ : Fin n).succ from rfl,
          wMod_aGen_u_succ]) i)
    (fun i f _ hfv ↦ Fin.lastCases
      (by rw [wMod_bGen_u_last, map_zero,
            show (⟨(Fin.last (n - 1)).val, _⟩ : Fin (n + 1)) =
              (⟨n - 1, by omega⟩ : Fin n).castSucc from Fin.ext (by simp),
            wMod_bGen_u_castSucc, hvL_mk])
      (fun j ↦ by
        rw [wMod_bGen_u_castSucc, hfv,
          show (⟨(j.castSucc).val, _⟩ : Fin (n + 1)) =
            (⟨j.val, by omega⟩ : Fin n).castSucc from rfl, wMod_bGen_u_castSucc]) i)
    (wMod_aGen_v k hσ hτ hστ) (wMod_bGen_v k hσ hτ hστ)
    (fun _ ↦ wMod_aGen_v k hσ hτ hστ _) (fun _ ↦ wMod_bGen_v k hσ hτ hστ _)
    (fun W huW hvW ↦ by
      have hvN : ∀ j : Fin n, (LinearMap.range φ).mkQ (wV k hσ hτ hστ j) ∈ W := fun j ↦ by
        by_cases hj : j.val < n - 1
        · exact hvW ⟨j.val, hj⟩
        · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hvL_mk]; exact W.zero_mem
      refine ⟨fun i ↦ ?_, hvN⟩
      by_cases hi : i.val < n
      · exact huW ⟨i.val, by omega⟩
      · rw [show i = Fin.last n from Fin.ext (by simp; omega)]
        obtain ⟨c, μ, hc, hu, -⟩ := et_injective_image_wMod k hσ hτ hστ (by omega) φ hφ
        exact mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN)
    (by
      rw [wMod_finrank, wMod_finrank, ePolyMod_finrank k hσ hτ hστ Polynomial.monic_X 1,
        Polynomial.natDegree_X]; omega)

/-- **Lemma 4.12 (`lem:cokerW`, `E_∞` case)**: for `n ≥ 2` and injective
`φ : E_∞ →ₗ[k[G]] W_{2n+1}`, we have `W_{2n+1} / im(φ) ≃ W_{2n-1}`. -/
theorem coker_einf_wMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    Nonempty ((WMod k hσ hτ hστ n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      WMod k hσ hτ hστ (n - 1)) := by
  have hv0_mk : (LinearMap.range φ).mkQ (wV k hσ hτ hστ ⟨0, by omega⟩) = 0 :=
    mkQ_eq_zero_of_mem (einf_injective_mem_range_wMod k hσ hτ hστ (by omega) φ hφ).1
  refine quotient_range_equiv_of_uv hσ hτ hστ hφ
    (wBasis k hσ hτ hστ n) (wBasis k hσ hτ hστ (n - 1))
    (wBasis_inl k hσ hτ hστ n) (wBasis_inr k hσ hτ hστ n)
    (wBasis_inl k hσ hτ hστ (n - 1)) (wBasis_inr k hσ hτ hστ (n - 1))
    (fun i ↦ wU k hσ hτ hστ ⟨i.val + 1, by omega⟩) (fun j ↦ wV k hσ hτ hστ ⟨j.val + 1, by omega⟩)
    (fun i f _ hfv ↦ Fin.cases
      (by rw [wMod_aGen_u_zero, map_zero,
            show (⟨(0 : Fin ((n - 1) + 1)).val + 1, _⟩ : Fin (n + 1)) =
              (⟨0, by omega⟩ : Fin n).succ from rfl, wMod_aGen_u_succ, hv0_mk])
      (fun j ↦ by
        rw [wMod_aGen_u_succ, hfv,
          show (⟨(j.succ).val + 1, _⟩ : Fin (n + 1)) =
            (⟨j.val + 1, by omega⟩ : Fin n).succ from rfl, wMod_aGen_u_succ]) i)
    (fun i f _ hfv ↦ Fin.lastCases
      (by rw [wMod_bGen_u_last, map_zero,
            show (⟨(Fin.last (n - 1)).val + 1, _⟩ : Fin (n + 1)) = Fin.last n from
              Fin.ext (by simp; omega), wMod_bGen_u_last, map_zero])
      (fun j ↦ by
        rw [wMod_bGen_u_castSucc, hfv,
          show (⟨(j.castSucc).val + 1, _⟩ : Fin (n + 1)) =
            (⟨j.val + 1, by omega⟩ : Fin n).castSucc from rfl, wMod_bGen_u_castSucc]) i)
    (wMod_aGen_v k hσ hτ hστ) (wMod_bGen_v k hσ hτ hστ)
    (fun _ ↦ wMod_aGen_v k hσ hτ hστ _) (fun _ ↦ wMod_bGen_v k hσ hτ hστ _)
    (fun W huW hvW ↦ by
      have hvN : ∀ j : Fin n, (LinearMap.range φ).mkQ (wV k hσ hτ hστ j) ∈ W := fun j ↦ by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hv0_mk]; exact W.zero_mem
        · rw [show j = ⟨(j.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hvW ⟨j.val - 1, by omega⟩
      refine ⟨fun i ↦ ?_, hvN⟩
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · rw [show i = 0 from Fin.ext hi0]
        obtain ⟨c, μ, hc, hu, -⟩ := einf_injective_image_wMod k hσ hτ hστ (by omega) φ hφ
        exact mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN
      · rw [show i = ⟨(i.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact huW ⟨i.val - 1, by omega⟩)
    (by rw [wMod_finrank, wMod_finrank, eInfMod_finrank]; omega)

/-- **Lemma 4.12 (`lem:cokerW`, `E_{t+1}` case)**: for `n ≥ 2` and injective
`φ : E_{t+1} →ₗ[k[G]] W_{2n+1}`, we have `W_{2n+1} / im(φ) ≃ W_{2n-1}`. -/
theorem coker_et1_wMod {n : ℕ} (hn : 2 ≤ n)
    (φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] WMod k hσ hτ hστ n)
    (hφ : Function.Injective φ) :
    Nonempty ((WMod k hσ hτ hστ n ⧸ LinearMap.range φ) ≃ₗ[k[G]]
      WMod k hσ hτ hστ (n - 1)) := by
  let p := (LinearMap.range φ).mkQ
  have hvSum_mk : p (∑ j : Fin n, wV k hσ hτ hστ j) = 0 :=
    mkQ_eq_zero_of_mem (et1_injective_mem_range_wMod k hσ hτ hστ φ hφ).1
  let γ : (m : ℕ) → m < n → WMod k hσ hτ hστ n :=
    fun m _ ↦ ∑ r : Fin (m + 1), wU k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩
  let δ : (m : ℕ) → m < n - 1 → WMod k hσ hτ hστ n :=
    fun m _ ↦ ∑ r : Fin (m + 1), wV k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩
  have ha_γ_succ : ∀ (m : ℕ) (hm : m < n - 1),
      aGen k σ • γ (m + 1) (by omega) = δ m hm := fun m _ ↦ by
    dsimp [γ, δ]; rw [Finset.smul_sum, Fin.sum_univ_succ,
      show aGen k σ • wU k hσ hτ hστ (⟨(0 : Fin (m + 2)).val, _⟩ : Fin (n + 1)) = 0 from
        wMod_aGen_u_zero k hσ hτ hστ n, zero_add]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show (⟨(r.succ).val, _⟩ : Fin (n + 1)) = (⟨r.val, by have := r.isLt; omega⟩ : Fin n).succ
        from rfl, wMod_aGen_u_succ]
  have hb_γ : ∀ (m : ℕ) (hm : m < n),
      bGen k τ • γ m hm =
        ∑ r : Fin (m + 1), wV k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩ := fun m _ ↦ by
    dsimp [γ]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (⟨r.val, _⟩ : Fin (n + 1)) = (⟨r.val, by have := r.isLt; omega⟩ : Fin n).castSucc
      from rfl, wMod_bGen_u_castSucc]
  refine quotient_range_equiv_of_uv hσ hτ hστ hφ
    (wBasis k hσ hτ hστ n) (wBasis k hσ hτ hστ (n - 1))
    (wBasis_inl k hσ hτ hστ n) (wBasis_inr k hσ hτ hστ n)
    (wBasis_inl k hσ hτ hστ (n - 1)) (wBasis_inr k hσ hτ hστ (n - 1))
    (fun i ↦ γ i.val (by omega)) (fun j ↦ δ j.val j.isLt)
    (fun i f _ hfv ↦ Fin.cases
      (by rw [wMod_aGen_u_zero, map_zero]; dsimp only [γ]
          rw [Finset.smul_sum, Finset.sum_eq_zero fun r _ ↦ by
            rw [show (⟨r.val, _⟩ : Fin (n + 1)) = 0 from
              Fin.ext (by simp [Nat.lt_one_iff.mp r.isLt]), wMod_aGen_u_zero],
            map_zero])
      (fun j ↦ by
        rw [wMod_aGen_u_succ, hfv]; exact (congrArg _ (ha_γ_succ j.val j.isLt)).symm) i)
    (fun i f _ hfv ↦ Fin.lastCases
      (by have hL : (Fin.last (n - 1)).val < n := by simp; omega
          rw [wMod_bGen_u_last, map_zero, hb_γ _ hL]
          have hsum_eq : (∑ r : Fin ((Fin.last (n - 1)).val + 1),
              wV k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩) =
              ∑ r : Fin n, wV k hσ hτ hστ r :=
            Fintype.sum_equiv (finCongr (by simp; omega)) _ _ fun _ ↦ rfl
          rw [hsum_eq, hvSum_mk])
      (fun j ↦ by
        rw [wMod_bGen_u_castSucc, hfv]; exact (congrArg _ (hb_γ j.val (by omega))).symm) i)
    (wMod_aGen_v k hσ hτ hστ) (wMod_bGen_v k hσ hτ hστ)
    (fun _ ↦ by
      dsimp [δ]; rw [Finset.smul_sum, Finset.sum_eq_zero fun _ _ ↦ wMod_aGen_v _ _ _ _ _])
    (fun _ ↦ by
      dsimp [δ]; rw [Finset.smul_sum, Finset.sum_eq_zero fun _ _ ↦ wMod_bGen_v _ _ _ _ _])
    (fun W huW hvW ↦ by
      have hv_lt := mem_of_partialSum_mem (W := W) (b := n - 1)
        (fun m hm ↦ p (wV k hσ hτ hστ ⟨m, by omega⟩))
        fun m hm ↦ by rw [← map_sum]; exact hvW ⟨m, hm⟩
      have hvN : ∀ j : Fin n, p (wV k hσ hτ hστ j) ∈ W := fun j ↦ by
        by_cases hj : j.val < n - 1
        · exact hv_lt j.val hj
        · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          have hsplit : (∑ r : Fin n, wV k hσ hτ hστ r) =
              (∑ r : Fin (n - 1), wV k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩) +
                wV k hσ hτ hστ ⟨n - 1, by omega⟩ := by
            let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
            rw [← eFin.sum_comp, Fin.sum_univ_castSucc]; rfl
          have h0 : p (∑ r : Fin (n - 1), wV k hσ hτ hστ ⟨r.val, by have := r.isLt; omega⟩) +
              p (wV k hσ hτ hστ ⟨n - 1, by omega⟩) = 0 := by rw [← map_add, ← hsplit, hvSum_mk]
          rw [eq_neg_of_add_eq_zero_right h0, map_sum]
          exact W.neg_mem (W.sum_mem fun r _ ↦ hv_lt r.val r.isLt)
      have hu_lt := mem_of_partialSum_mem (W := W) (b := n)
        (fun m hm ↦ p (wU k hσ hτ hστ ⟨m, by omega⟩))
        fun m hm ↦ by rw [← map_sum]; exact huW ⟨m, by omega⟩
      refine ⟨fun i ↦ ?_, hvN⟩
      by_cases hi : i.val < n
      · exact hu_lt i.val hi
      · rw [show i = Fin.last n from Fin.ext (by simp; omega)]
        obtain ⟨c, μ, hc, hu, -⟩ := et1_injective_image_wMod k hσ hτ hστ φ hφ
        have huSum_mem := mkQ_mem_of_smul_add_sum_mem (LinearMap.range φ) hc ⟨_, hu⟩ hvN
        rw [Fin.sum_univ_castSucc, map_add, map_sum] at huSum_mem
        have hsum_lt : (∑ r : Fin n, p (wU k hσ hτ hστ r.castSucc)) ∈ W :=
          W.sum_mem fun r _ ↦ hu_lt r.val r.isLt
        have hsub := W.sub_mem huSum_mem hsum_lt
        rwa [add_sub_cancel_left] at hsub)
    (by
      obtain ⟨hf, _, hfd⟩ := poly_X_add_one_props k
      rw [wMod_finrank, wMod_finrank, ePolyMod_finrank k hσ hτ hστ hf 1, hfd]; omega)

end CokernelLemmas

end Papers.arxiv_2507_11469
