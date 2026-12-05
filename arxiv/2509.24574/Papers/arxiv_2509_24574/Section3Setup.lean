module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.ExpPolynomial
public import Papers.arxiv_2509_24574.PBWAction

/-!
# Whittaker Pair $(\mathfrak{g}, \mathfrak{g}_{\ge N})$, Reducibility, and Whittaker Vectors

Formalization of Section 2.2 (for $\mathfrak{g}_{\ge N}$), Proposition 3.4, and Proposition 3.10 of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Definitions and Results

* `gLtBasis`, `gGeBasis`, `gGePBWBasis`: PBW basis of $W(\mathfrak{g}_{\ge N}, \psi)$ indexed by
  finite multi-indices on `PBWMode (LtDeg N)`.
* `gGeWhittakerPair`: $(\mathfrak{g}, \mathfrak{g}_{\ge N})$ is a Whittaker pair for every
  $N \ge 1$.
* `gGeModeFun` and `gGeModeFun_eq_zero_of_ge_two_mul_add_one`: the associated
  linear functionals $\psi_n \in \mathcal{A}^*$ ($n \ge N$) and the vanishing $\psi_i = 0$ for
  $i \ge 2N + 1$.
* `isReducible_of_whittakerVector_mode_poly`: general reducibility criterion for any universal
  Whittaker module admitting a nonzero polynomial-mode Whittaker vector at a fixed degree.
* `isReducible_gGe_of_mem_expPolySubmodule` (**Proposition 3.4**): if
  $\psi_{2N-1}, \psi_{2N} \in \mathcal{E}$, then $W(\mathfrak{g}_{\ge N}, \psi)$ is reducible.
* `prod_DPoly_mem_whittakerSpace_gGe` (**Proposition 3.10**): for
  $f_1, \dots, f_s \in \mathrm{Ann}(\psi_{2N-1}) \cap \mathrm{Ann}(\psi_{2N})$, the product
  $\prod_{j=1}^s \mathrm{D}(N-1, f_j) v_\psi$ lies in $W(\mathfrak{g}_{\ge N}, \psi)_\psi$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra

/-! ### 1. PBW Basis for $W(\mathfrak{g}_{\ge N}, \psi)$ -/

/-- Degree indices $-1 \le r < N$ for the complementary submodule $\mathfrak{g}_{< N}$. -/
abbrev LtDeg (N : ℕ) := {r : ℤ // -1 ≤ r ∧ r < (N : ℤ)}

/-- Degree indices $r \ge N$ for the subalgebra $\mathfrak{g}_{\ge N}$. -/
abbrev GeDeg (N : ℕ) := {r : ℤ // (N : ℤ) ≤ r}

private noncomputable def basisOfSubmoduleSpan {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) :
    Module.Basis s ℂ (Submodule.span ℂ (b '' s)) :=
  (Module.Basis.span
    (b.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (Set.image_eq_range b s).symm))

private lemma coe_basisOfSubmoduleSpan {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) (x : s) :
    (basisOfSubmoduleSpan b s x : M) = b x.1 := by
  simp only [basisOfSubmoduleSpan, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]
  rfl

private lemma gLtSubmodule_eq_span (N : ℕ) :
    gLtSubmodule N = Submodule.span ℂ (loopWittBasis '' {p : WittIndex × ℤ | p.1.1 < (N : ℤ)}) := by
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, k, hnN, rfl⟩
    exact Submodule.subset_span ⟨(⟨n, hn⟩, k), hnN, loopWittBasis_apply _⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨n, hn⟩, k⟩, hnN, rfl⟩
    rw [loopWittBasis_apply]
    exact D_mem_gLtSubmodule hn hnN k

private lemma gGe_eq_span (N : ℕ) :
    (gGe N : Submodule ℂ LoopWitt) =
      Submodule.span ℂ (loopWittBasis '' {p : WittIndex × ℤ | (N : ℤ) ≤ p.1.1}) := by
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, k, hnN, rfl⟩
    exact Submodule.subset_span ⟨(⟨n, hn⟩, k), hnN, loopWittBasis_apply _⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨n, hn⟩, k⟩, hnN, rfl⟩
    rw [loopWittBasis_apply]
    exact D_mem_gGe hn hnN k

/-- Ordered `ℂ`-basis of $\mathfrak{g}_{< N}$ indexed by `PBWMode (LtDeg N)`. -/
noncomputable def gLtBasis (N : ℕ) : Module.Basis (PBWMode (LtDeg N)) ℂ (gLtSubmodule N) :=
  let eSub := basisOfSubmoduleSpan loopWittBasis {p : WittIndex × ℤ | p.1.1 < (N : ℤ)}
  let eDom : PBWMode (LtDeg N) ≃ {p : WittIndex × ℤ | p.1.1 < (N : ℤ)} :=
    { toFun := fun x ↦ ⟨(⟨x.deg.1, x.deg.2.1⟩, x.mode), x.deg.2.2⟩
      invFun := fun p ↦ ⟨⟨p.1.1.1, p.1.1.2, p.2⟩, p.1.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  (eSub.reindex eDom.symm).map (LinearEquiv.ofEq _ _ (gLtSubmodule_eq_span N).symm)

theorem coe_gLtBasis (N : ℕ) (x : PBWMode (LtDeg N)) :
    (gLtBasis N x : LoopWitt) = D x.deg.1 x.deg.2.1 x.mode := by
  rw [gLtBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpan, loopWittBasis_apply]
  rfl

/-- Ordered `ℂ`-basis of $\mathfrak{g}_{\ge N}$ indexed by `PBWMode (GeDeg N)`. -/
noncomputable def gGeBasis (N : ℕ) : Module.Basis (PBWMode (GeDeg N)) ℂ (gGe N) :=
  let eSub := basisOfSubmoduleSpan loopWittBasis {p : WittIndex × ℤ | (N : ℤ) ≤ p.1.1}
  let eDom : PBWMode (GeDeg N) ≃ {p : WittIndex × ℤ | (N : ℤ) ≤ p.1.1} :=
    { toFun := fun x ↦ ⟨(⟨x.deg.1, by have := x.deg.2; omega⟩, x.mode), x.deg.2⟩
      invFun := fun p ↦ ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  (eSub.reindex eDom.symm).map (LinearEquiv.ofEq _ _ (gGe_eq_span N).symm)

theorem coe_gGeBasis (N : ℕ) (x : PBWMode (GeDeg N)) :
    (gGeBasis N x : LoopWitt) = D x.deg.1 (by have := x.deg.2; omega) x.mode := by
  rw [gGeBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpan, loopWittBasis_apply]
  rfl

/-- The PBW basis of $W(\mathfrak{g}_{\ge N}, \psi)$ indexed by `PBWMode (LtDeg N) →₀ ℕ`. -/
noncomputable def gGePBWBasis (N : ℕ) (ψ : WhittakerFunction (gGe N)) :
    Module.Basis (PBWMode (LtDeg N) →₀ ℕ) ℂ (UniversalWhittakerModule (gGe N) ψ) :=
  pbwBasisVec (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)

theorem gGePBWBasis_apply (N : ℕ) (ψ : WhittakerFunction (gGe N))
    (α : PBWMode (LtDeg N) →₀ ℕ) :
    gGePBWBasis N ψ α =
      pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))
        (α.toMultiset.sort (· ≤ ·)) • whittakerGen (gGe N) ψ :=
  pbwBasisVec_apply (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N) α

@[simp]
theorem gGePBWBasis_zero (N : ℕ) (ψ : WhittakerFunction (gGe N)) :
    gGePBWBasis N ψ 0 = whittakerGen (gGe N) ψ :=
  pbwBasisVec_zero (gGe N) ψ (isCompl_gLtSubmodule_gGe N) (gLtBasis N) (gGeBasis N)

/-! ### 2. Whittaker Pair $(\mathfrak{g}, \mathfrak{g}_{\ge N})$ and Mode Functionals $\psi_n$ -/

private noncomputable def loopWittDegGe (d : ℤ) : Submodule ℂ LoopWitt :=
  Submodule.span ℂ
    {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), d ≤ n ∧ x = D n hn k}

private lemma D_mem_loopWittDegGe {d n : ℤ} (hn : -1 ≤ n) (hd : d ≤ n) (k : ℤ) :
    D n hn k ∈ loopWittDegGe d :=
  Submodule.subset_span ⟨n, hn, k, hd, rfl⟩

private lemma loopWittDegGe_eq_top (z : LoopWitt) : z ∈ loopWittDegGe (-1) := by
  rw [← loopWittBasis.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem (loopWittDegGe (-1)) fun p _ ↦
    Submodule.smul_mem (loopWittDegGe (-1)) _ ?_
  rw [loopWittBasis_apply]
  exact D_mem_loopWittDegGe p.1.2 p.1.2 p.2

private lemma loopWittDegGe_le_gGe {N : ℕ} {d : ℤ} (hd : (N : ℤ) ≤ d) :
    loopWittDegGe d ≤ (gGe N : Submodule ℂ LoopWitt) := by
  rw [loopWittDegGe, Submodule.span_le]
  rintro _ ⟨n, hn, k, hdn, rfl⟩
  exact D_mem_gGe hn (le_trans hd hdn) k

private lemma lie_D_mem_loopWittDegGe {N : ℕ} {d m : ℤ} (hm : -1 ≤ m) (hmN : (N : ℤ) ≤ m)
    (k : ℤ) {y : LoopWitt} (hy : y ∈ loopWittDegGe d) :
    ⁅D m hm k, y⁆ ∈ loopWittDegGe (d + (N : ℤ)) := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨n, hn, l, hdn, rfl⟩
    rw [lie_D]
    have hmn : -1 ≤ m + n := by omega
    simp only [hmn, ↓reduceDIte]
    rw [← Int.cast_smul_eq_zsmul ℂ (n - m)]
    exact Submodule.smul_mem (loopWittDegGe (d + (N : ℤ))) ((n - m : ℤ) : ℂ)
      (D_mem_loopWittDegGe hmn (by omega) (k + l))
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih

private lemma lie_gGe_mem_loopWittDegGe {N : ℕ} {d : ℤ} {x y : LoopWitt}
    (hx : x ∈ gGe N) (hy : y ∈ loopWittDegGe d) :
    ⁅x, y⁆ ∈ loopWittDegGe (d + (N : ℤ)) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨m, hm, k, hmN, rfl⟩
    exact lie_D_mem_loopWittDegGe hm hmN k hy
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

private lemma foldr_bracket_mk_gGe (N : ℕ) (xs : List (gGe N)) (z : LoopWitt) :
    xs.foldr (fun (x : gGe N) (q : LoopWitt ⧸ (gGe N).toLieSubmodule) ↦ ⁅x, q⁆)
        (Submodule.Quotient.mk z : LoopWitt ⧸ (gGe N).toLieSubmodule) =
      Submodule.Quotient.mk
        (xs.foldr (fun (x : gGe N) (t : LoopWitt) ↦ ⁅(x : LoopWitt), t⁆) z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    rfl

private lemma foldr_gGe_mem_loopWittDegGe {N : ℕ} (xs : List (gGe N)) (z : LoopWitt) :
    xs.foldr (fun (x : gGe N) (t : LoopWitt) ↦ ⁅(x : LoopWitt), t⁆) z ∈
      loopWittDegGe (-1 + (xs.length : ℤ) * (N : ℤ)) := by
  induction xs with
  | nil =>
    simpa using loopWittDegGe_eq_top z
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    have hmem := lie_gGe_mem_loopWittDegGe x.property ih
    have heq : -1 + (xs.length : ℤ) * (N : ℤ) + (N : ℤ) =
        -1 + ((xs.length + 1 : ℕ) : ℤ) * (N : ℤ) := by
      push_cast; ring
    rwa [heq] at hmem

private lemma lowerCentralSeries_gGe_le (N : ℕ) (k : ℕ) :
    (LieModule.lowerCentralSeries ℂ (gGe N) (gGe N) k : Submodule ℂ (gGe N)).map (gGe N).subtype ≤
      (gGe ((k + 1) * N) : Submodule ℂ LoopWitt) := by
  induction k with
  | zero =>
    rintro _ ⟨x, _, rfl⟩
    simp
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, Submodule.map_le_iff_le_comap]
    change (LieSubmodule.toSubmodule (⁅⊤, LieModule.lowerCentralSeries ℂ (gGe N) (gGe N) k⁆)) ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro _ ⟨x, y, _, rfl⟩
    change ⁅((x : gGe N) : LoopWitt), ((y : gGe N) : LoopWitt)⁆ ∈
      (gGe ((k + 1 + 1) * N) : Submodule ℂ LoopWitt)
    have hy_mem : ((y : gGe N) : LoopWitt) ∈ loopWittDegGe (((k + 1) * N : ℕ) : ℤ) :=
      (Submodule.span_le.mpr (by
        rintro _ ⟨m, hm, r, hmN, rfl⟩
        exact D_mem_loopWittDegGe hm hmN r)) (ih (Submodule.mem_map_of_mem y.property))
    have hbr := lie_gGe_mem_loopWittDegGe (x : gGe N).property hy_mem
    refine loopWittDegGe_le_gGe ?_ hbr
    push_cast
    linarith

/-- **Section 2.2**: $(\mathfrak{g}, \mathfrak{g}_{\ge N})$ is a Whittaker pair for every
$N \ge 1$. -/
theorem gGeWhittakerPair (N : ℕ) (hN : 1 ≤ N) :
    IsWhittakerPair LoopWitt (gGe N) := by
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨N + 1, fun xs hxs ↦ ?_⟩
    rw [foldr_bracket_mk_gGe, Submodule.Quotient.mk_eq_zero]
    refine loopWittDegGe_le_gGe ?_ (foldr_gGe_mem_loopWittDegGe xs z)
    rw [hxs]
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
    have hprod : (1 : ℤ) * (N : ℤ) ≤ (N : ℤ) * (N : ℤ) :=
      mul_le_mul_of_nonneg_right hN1 (by omega)
    push_cast
    linarith
  · rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_iInf] at hx
    ext1
    change (x : LoopWitt) = 0
    apply loopWittBasis.repr.injective
    ext p
    simp only [map_zero, Finsupp.zero_apply]
    let k : ℕ := (p.1.1 + 2).toNat
    have hxk : (x : LoopWitt) ∈ (gGe ((k + 1) * N) : Submodule ℂ LoopWitt) :=
      lowerCentralSeries_gGe_le N k (Submodule.mem_map_of_mem (hx k))
    have hspan :
        (gGe ((k + 1) * N) : Submodule ℂ LoopWitt) ≤
          Submodule.span ℂ (loopWittBasis '' {q : WittIndex × ℤ |
            (((k + 1) * N : ℕ) : ℤ) ≤ q.1.1}) := by
      rw [gGe_eq_span]
    have hnot : p ∉ {q : WittIndex × ℤ | (((k + 1) * N : ℕ) : ℤ) ≤ q.1.1} := by
      simp only [Set.mem_ofPred_eq, not_le]
      have hk1 : p.1.1 + 2 ≤ (k : ℤ) := Int.self_le_toNat (p.1.1 + 2)
      have hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
      have hprod : ((k + 1 : ℕ) : ℤ) * 1 ≤ ((k + 1 : ℕ) : ℤ) * (N : ℤ) :=
        mul_le_mul_of_nonneg_left hN1 (by positivity)
      push_cast at hprod ⊢
      linarith
    have hker : ∀ y ∈ Submodule.span ℂ (loopWittBasis '' {q : WittIndex × ℤ |
        (((k + 1) * N : ℕ) : ℤ) ≤ q.1.1}), (loopWittBasis.repr y) p = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hq =>
        rcases hq with ⟨q, hq_ge, rfl⟩
        rw [loopWittBasis.repr_self, Finsupp.single_apply]
        have hqp : q ≠ p := fun h ↦ hnot (h ▸ hq_ge)
        simp [hqp]
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂, add_zero]
      | smul c _ _ ih => rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ih, smul_zero]
    exact hker _ (hspan hxk)

/-- Equation `(2.4)`: for any Whittaker function $\psi : \mathfrak{g}_{\ge N} \to
\mathbb{C}$ and $n \ge N$, the induced linear functional $\psi_n \in \mathcal{A}^*$ defined by
$\psi_n(t^r) = \psi(\mathrm{d}_n \otimes t^r)$. -/
noncomputable def gGeModeFun (N : ℕ) (ψ : WhittakerFunction (gGe N)) (n : ℤ) (hn : (N : ℤ) ≤ n) :
    LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun r : ℤ ↦
    ψ.apply ⟨D n (by omega) r, D_mem_gGe (by omega) hn r⟩

@[simp]
theorem gGeModeFun_T (N : ℕ) (ψ : WhittakerFunction (gGe N)) (n : ℤ) (hn : (N : ℤ) ≤ n)
    (r : ℤ) :
    gGeModeFun N ψ n hn (LaurentPolynomial.T r) =
      ψ.apply ⟨D n (by omega) r, D_mem_gGe (by omega) hn r⟩ :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ r

/-- For any Whittaker function $\psi : \mathfrak{g}_{\ge N} \to \mathbb{C}$ ($N \ge 1$),
$\psi_i = 0$ for all $i \ge 2N + 1$. -/
theorem gGeModeFun_eq_zero_of_ge_two_mul_add_one {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {i : ℤ} (hi : 2 * (N : ℤ) + 1 ≤ i) :
    gGeModeFun N ψ i (by omega) = 0 := by
  apply laurent_dual_ext
  intro r
  rw [gGeModeFun_T]
  let m : ℤ := i - (N : ℤ)
  have hmN : (N : ℤ) ≤ m := by omega
  let x : gGe N := ⟨D (N : ℤ) (by omega) 0, D_mem_gGe (by omega) le_rfl 0⟩
  let y : gGe N := ⟨D m (by omega) r, D_mem_gGe (by omega) hmN r⟩
  have hbr : ⁅x, y⁆ = (m - (N : ℤ)) • ⟨D i (by omega) r, D_mem_gGe (by omega) (by omega) r⟩ := by
    ext1
    change ⁅D (N : ℤ) (by omega) 0, D m (by omega) r⁆ =
      (m - (N : ℤ)) • D i (by omega) r
    rw [lie_D]
    have hNm : (N : ℤ) + m = i := by omega
    have h0r : (0 : ℤ) + r = r := zero_add r
    have hi_ge : -1 ≤ i := by omega
    simp [hNm, h0r, hi_ge]
  have h0 : ψ.apply ⁅x, y⁆ = 0 := ψ.apply_lie x y
  rw [hbr, ← Int.cast_smul_eq_zsmul ℂ, ψ.apply_smul] at h0
  have hcoeff : ((m - (N : ℤ) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : m - (N : ℤ) ≠ 0)
  exact (mul_eq_zero.mp h0).resolve_left hcoeff

/-! ### 3. General Cyclic Reducibility Criterion and Proposition 3.4 -/

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (F : ι → α →₀ M) (x : α) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma exists_max_lth_and_coeff {R : Type*} (S : Finset (PBWMode R →₀ ℕ)) (hS : S.Nonempty)
    (p₀ : PBWMode R) :
    ∃ α₀ ∈ S, ∀ α ∈ S, lth α ≤ lth α₀ ∧ (lth α = lth α₀ → α p₀ ≤ α₀ p₀) := by
  let L_max : ℕ := S.sup lth
  have hS_max : (S.filter (fun α ↦ lth α = L_max)).Nonempty := by
    obtain ⟨α, hαS, hαeq⟩ := Finset.exists_mem_eq_sup S hS lth
    exact ⟨α, Finset.mem_filter.mpr ⟨hαS, hαeq.symm⟩⟩
  obtain ⟨α₀, hα₀F, hα₀_max⟩ :=
    Finset.exists_max_image (S.filter (fun α ↦ lth α = L_max)) (fun α ↦ α p₀) hS_max
  obtain ⟨hα₀S, hα₀L⟩ := Finset.mem_filter.mp hα₀F
  refine ⟨α₀, hα₀S, fun α hαS ↦ ?_⟩
  have hle : lth α ≤ L_max := Finset.le_sup hαS
  refine ⟨hα₀L ▸ hle, fun heq ↦ ?_⟩
  exact hα₀_max α (Finset.mem_filter.mpr ⟨hαS, heq.trans hα₀L⟩)

/-- **Polynomial-Mode Reducibility Criterion**: if $W(\mathfrak{a}, \phi)$ admits a nonzero
Whittaker vector $u = \sum_{j=0}^q c_j e_b(r_0, j) v_\phi$ ($q \ge 1$, $c_q \ne 0$) supported at a
fixed degree $r_0 \in R$, then $W(\mathfrak{a}, \phi)$ is not irreducible. -/
theorem isReducible_of_whittakerVector_mode_poly
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (φ : WhittakerFunction a)
    {b : Submodule ℂ L} (hcompl : IsCompl b (a : Submodule ℂ L))
    {R ι_a : Type*} [LinearOrder R] [LinearOrder ι_a]
    (e_b : Module.Basis (PBWMode R) ℂ b) (e_a : Module.Basis ι_a ℂ a)
    (r₀ : R) (q : ℕ) (hq : 1 ≤ q) (c : ℕ → ℂ) (hcq : c q ≠ 0)
    (hu_whit :
      (∑ j ∈ Finset.range (q + 1),
        c j • (UniversalEnvelopingAlgebra.ι ℂ (e_b ⟨r₀, (j : ℤ)⟩ : L) • whittakerGen a φ)) ∈
        whittakerSpace a φ (UniversalWhittakerModule a φ)) :
    ¬ LieModule.IsIrreducible ℂ L (UniversalWhittakerModule a φ) := by
  classical
  let B := pbwBasisVec a φ hcompl e_b e_a
  let u : UniversalWhittakerModule a φ :=
    ∑ j ∈ Finset.range (q + 1),
      c j • (UniversalEnvelopingAlgebra.ι ℂ (e_b ⟨r₀, (j : ℤ)⟩ : L) • whittakerGen a φ)
  have hu_single : ∀ j : ℕ,
      UniversalEnvelopingAlgebra.ι ℂ (e_b ⟨r₀, (j : ℤ)⟩ : L) • whittakerGen a φ =
        B (Finsupp.single ⟨r₀, (j : ℤ)⟩ 1) := by
    intro j
    simp [B, pbwBasisVec_apply, Finsupp.toMultiset_single, pbwMonomial_cons, pbwMonomial_nil]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcoord := congrArg (fun v ↦ (B.repr v) (Finsupp.single ⟨r₀, (q : ℤ)⟩ 1)) hu0
    simp only [u, hu_single, map_sum, map_smul, B.repr_self, map_zero, Finsupp.zero_apply] at hcoord
    rw [finsupp_finset_sum_apply] at hcoord
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
      Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0), smul_eq_mul] at hcoord
    have hsum :
        (∑ x ∈ Finset.range (q + 1),
          c x * if (⟨r₀, (x : ℤ)⟩ : PBWMode R) = ⟨r₀, (q : ℤ)⟩ then (1 : ℂ) else 0) = c q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hjq
        have hne : (⟨r₀, (j : ℤ)⟩ : PBWMode R) ≠ ⟨r₀, (q : ℤ)⟩ := by
          intro h
          exact hjq (Nat.cast_injective (congrArg PBWMode.mode h))
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hnot
    rw [hsum] at hcoord
    exact hcq hcoord
  intro hirr
  have : Nontrivial (UniversalWhittakerModule a φ) := ⟨⟨u, 0, hu_ne⟩⟩
  have hspan_ne : LieSubmodule.lieSpan ℂ L ({u} : Set (UniversalWhittakerModule a φ)) ≠ ⊥ := by
    intro hbot
    have hu_mem : u ∈ LieSubmodule.lieSpan ℂ L ({u} : Set (UniversalWhittakerModule a φ)) :=
      LieSubmodule.subset_lieSpan (Set.mem_singleton u)
    rw [hbot] at hu_mem
    exact hu_ne hu_mem
  have hspan_top : LieSubmodule.lieSpan ℂ L ({u} : Set (UniversalWhittakerModule a φ)) = ⊤ :=
    (hirr.eq_bot_or_eq_top _).resolve_left hspan_ne
  let M_sub : Submodule ℂ (UniversalWhittakerModule a φ) :=
    Submodule.span ℂ {v | ∃ α : PBWMode R →₀ ℕ,
      v = pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u}
  have hM_le : (LieSubmodule.lieSpan ℂ L {u} : Submodule ℂ (UniversalWhittakerModule a φ)) ≤
      M_sub := by
    let M_lie : LieSubmodule ℂ L (UniversalWhittakerModule a φ) :=
      { toSubmodule := M_sub
        lie_mem := by
          intro y w hw
          have hy_mul : ∀ (X : UniversalEnvelopingAlgebra ℂ L), X • u ∈ M_sub := by
            intro X
            let relB := LieSubalgebra.relativePBWBasis a hcompl e_b e_a
            have hX : X = ∑ p ∈ (relB.repr X).support, (relB.repr X p) • relB p := by
              conv_lhs => rw [← relB.linearCombination_repr X, Finsupp.linearCombination_apply]
              rfl
            rw [hX, Finset.sum_smul]
            refine Submodule.sum_mem M_sub fun p _ ↦ ?_
            rw [smul_assoc, LieSubalgebra.relativePBWBasis_apply, mul_smul]
            have ha_act : ∀ ua : UniversalEnvelopingAlgebra ℂ a,
                TauCeti.UniversalEnvelopingAlgebra.map ℂ a.incl ua • u =
                  φ.toAlgebraHom ua • u := by
              intro ua
              induction ua using induction_ι with
              | algebraMap c =>
                rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, algebraMap_smul]
              | ι x =>
                rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, φ.toAlgebraHom_ι]
                have hx_u := hu_whit x
                rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hx_u
                exact hx_u
              | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, add_smul, add_smul, ih₁, ih₂]
              | mul u₁ u₂ ih₁ ih₂ =>
                rw [map_mul, map_mul, mul_smul, ih₂, smul_comm, ih₁, ← mul_smul,
                  mul_comm (φ.toAlgebraHom u₁)]
            rw [ha_act, smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _)
              (φ.toAlgebraHom (e_a.pbwBasis p.2)), ← mul_smul]
            exact Submodule.smul_mem M_sub ((relB.repr X) p * φ.toAlgebraHom (e_a.pbwBasis p.2))
              (Submodule.subset_span ⟨p.1, rfl⟩)
          induction hw using Submodule.span_induction with
          | mem _ hα =>
            rcases hα with ⟨α, rfl⟩
            change ⁅y, pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u⁆ ∈
              M_sub
            rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, ← mul_smul]
            exact hy_mul _
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem M_sub ih₁ ih₂
          | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem M_sub c ih }
    have hu_mem_M : u ∈ (M_lie : Set (UniversalWhittakerModule a φ)) :=
      Submodule.subset_span ⟨0, by simp [Finsupp.toMultiset_zero, pbwMonomial_nil]⟩
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hu_mem_M)
  have hgen_mem : whittakerGen a φ ∈ M_sub := hM_le (by rw [hspan_top]; trivial)
  rw [Submodule.mem_span_set] at hgen_mem
  obtain ⟨f, hf_supp, hf_eq⟩ := hgen_mem
  let mapVec (α : PBWMode R →₀ ℕ) : UniversalWhittakerModule a φ :=
    pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) • u
  let α_of (v : UniversalWhittakerModule a φ) : PBWMode R →₀ ℕ :=
    if hv : v ∈ f.support then Classical.choose (hf_supp hv) else 0
  let g (α : PBWMode R →₀ ℕ) : ℂ :=
    ∑ v ∈ f.support with α_of v = α, f v
  let S : Finset (PBWMode R →₀ ℕ) := (f.support.image α_of).filter (fun α ↦ g α ≠ 0)
  have hg_eq : ∑ α ∈ S, g α • mapVec α = whittakerGen a φ := by
    have hfilt : ∑ α ∈ S, g α • mapVec α = ∑ α ∈ f.support.image α_of, g α • mapVec α := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α _ hnot ↦ ?_
      have hg0 : g α = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      simp [hg0]
    rw [hfilt]
    have hfib : (∑ α ∈ f.support.image α_of, g α • mapVec α) =
        ∑ α ∈ f.support.image α_of, ∑ v ∈ f.support with α_of v = α, f v • mapVec (α_of v) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [g]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [(Finset.mem_filter.mp hv).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem α_of hv)]
    have hident : ∑ v ∈ f.support, f v • mapVec (α_of v) = ∑ v ∈ f.support, f v • v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      congr 1
      simp only [α_of, hv, ↓reduceDIte]
      exact (Classical.choose_spec (hf_supp hv)).symm
    rw [hident]
    exact hf_eq
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : whittakerGen a φ = 0 := by
      rw [← hg_eq, hemp, Finset.sum_empty]
    have hB0 : B 0 = 0 := (pbwBasisVec_zero a φ hcompl e_b e_a).trans h0
    exact B.ne_zero 0 hB0
  let p_q : PBWMode R := ⟨r₀, (q : ℤ)⟩
  obtain ⟨α₀, hα₀S, hα₀_max⟩ := exists_max_lth_and_coeff S hS p_q
  have hgα₀ : g α₀ ≠ 0 := (Finset.mem_filter.mp hα₀S).2
  let γ₀ : PBWMode R →₀ ℕ := α₀ + Finsupp.single p_q 1
  have hlth_γ₀ : lth γ₀ = lth α₀ + 1 := by simp [γ₀, lth_add, lth_single]
  have hgen_γ₀ : (B.repr (whittakerGen a φ)) γ₀ = 0 := by
    rw [← pbwBasisVec_zero a φ hcompl e_b e_a]
    change (B.repr (B 0)) γ₀ = 0
    rw [B.repr_self, Finsupp.single_apply]
    have hne : (0 : PBWMode R →₀ ℕ) ≠ γ₀ := by
      intro h
      have := congrArg lth h
      rw [lth_zero, hlth_γ₀] at this
      omega
    simp [hne]
  have hcoord_sum := congrArg (fun v ↦ (B.repr v) γ₀) hg_eq
  rw [hgen_γ₀, map_sum, finsupp_finset_sum_apply] at hcoord_sum
  have hterm_val : ∀ α ∈ S,
      (B.repr (g α • mapVec α)) γ₀ = if α = α₀ then g α₀ * c q else 0 := by
    intro α hαS
    have hg0 : g α ≠ 0 := (Finset.mem_filter.mp hαS).2
    obtain ⟨hlth_le, hpq_le⟩ := hα₀_max α hαS
    dsimp only [mapVec, u]
    rw [Finset.smul_sum, Finset.smul_sum, map_sum, finsupp_finset_sum_apply]
    have hj_val : ∀ j ∈ Finset.range (q + 1),
        (B.repr (g α •
          (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) •
            (c j • (UniversalEnvelopingAlgebra.ι ℂ (e_b ⟨r₀, (j : ℤ)⟩ : L) •
              whittakerGen a φ))))) γ₀ =
          if α = α₀ ∧ j = q then g α₀ * c q else 0 := by
      intro j _
      rw [smul_comm (pbwMonomial ℂ L (fun i ↦ (e_b i : L)) _) (c j)]
      let p_j : PBWMode R := ⟨r₀, (j : ℤ)⟩
      let w_j : List (PBWMode R) := α.toMultiset.sort (· ≤ ·) ++ [p_j]
      have hwj_multi : Multiset.toFinsupp (w_j : Multiset (PBWMode R)) =
          α + Finsupp.single p_j 1 := by
        have hms : (w_j : Multiset (PBWMode R)) = α.toMultiset + {p_j} := by
          dsimp only [w_j]
          rw [← Multiset.coe_add, Multiset.sort_eq]
          rfl
        rw [hms, map_add, Finsupp.toMultiset_toFinsupp, Multiset.toFinsupp_singleton]
      have hsingle : UniversalEnvelopingAlgebra.ι ℂ (e_b p_j : L) =
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) [p_j] := by
        simp [pbwMonomial_cons, pbwMonomial_nil]
      have hprod_eq :
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) (α.toMultiset.sort (· ≤ ·)) •
            (UniversalEnvelopingAlgebra.ι ℂ (e_b p_j : L) • whittakerGen a φ) =
          pbwMonomial ℂ L (fun i ↦ (e_b i : L)) w_j • whittakerGen a φ := by
        rw [← mul_smul, hsingle, ← pbwMonomial_append]
      obtain ⟨err, herr_mem, hwj_eq⟩ :=
        pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt a φ hcompl e_b e_a w_j
      rw [hprod_eq, hwj_eq, hwj_multi, map_smul, map_smul, map_add B.repr,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, smul_eq_mul]
      have herr_γ₀ : (B.repr err) γ₀ = 0 := by
        refine pbwSpanLt_induction a φ hcompl e_b e_a
          (p := fun v ↦ (B.repr v) γ₀ = 0) ?_ (by simp)
          (fun v₁ v₂ hv₁ hv₂ ↦ by
            rw [LinearEquiv.map_add, Finsupp.add_apply, hv₁, hv₂, add_zero])
          (fun s v hv ↦ by
            rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, hv, mul_zero])
          herr_mem
        intro β hβ
        have hwj_len : w_j.length = lth α + 1 := by
          simp only [w_j, List.length_append, List.length_singleton, Multiset.length_sort,
            Finsupp.card_toMultiset]
          rfl
        change (B.repr (B β)) γ₀ = 0
        rw [B.repr_self, Finsupp.single_apply]
        have hne : β ≠ γ₀ := by
          intro h
          subst h
          omega
        simp [hne]
      rw [herr_γ₀, add_zero]
      change g α * (c j * (B.repr (B (α + Finsupp.single p_j 1))) γ₀) = _
      rw [B.repr_self, Finsupp.single_apply]
      by_cases hcond : α = α₀ ∧ j = q
      · obtain ⟨rfl, rfl⟩ := hcond
        simp [γ₀, p_q, p_j]
      · have hne_γ₀ : α + Finsupp.single p_j 1 ≠ γ₀ := by
          intro heq
          by_cases hlth_eq : lth α = lth α₀
          · have hpq_eq := congrArg (fun f : PBWMode R →₀ ℕ ↦ f p_q) heq
            simp only [γ₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hpq_eq
            by_cases hjq : j = q
            · subst hjq
              have hαeq : α = α₀ := add_right_cancel heq
              exact hcond ⟨hαeq, rfl⟩
            · have hpne : p_j ≠ p_q := fun h ↦
                hjq (Nat.cast_injective (congrArg PBWMode.mode h))
              simp only [hpne, ↓reduceIte, add_zero] at hpq_eq
              have := hpq_le hlth_eq
              omega
          · have := congrArg lth heq
            simp only [γ₀, lth_add, lth_single] at this
            omega
        simp [hne_γ₀, hcond]
    rw [Finset.sum_congr rfl hj_val]
    by_cases hαeq : α = α₀
    · subst hαeq
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hjq; simp [hjq]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hnot
    · simp [hαeq]
  rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq' S α₀] at hcoord_sum
  simp only [hα₀S, ↓reduceIte] at hcoord_sum
  exact mul_ne_zero hgα₀ hcq hcoord_sum

/-- **Proposition 3.4**: if $\psi_{2N-1}, \psi_{2N} \in \mathcal{E}$,
then the universal Whittaker module $W(\mathfrak{g}_{\ge N}, \psi)$ is reducible. -/
theorem isReducible_gGe_of_mem_expPolySubmodule {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (h1 : gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) ∈ expPolySubmodule)
    (h2 : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule) :
    ¬ LieModule.IsIrreducible ℂ LoopWitt (UniversalWhittakerModule (gGe N) ψ) := by
  obtain ⟨P, hdeg, hP₁, hP₂⟩ := exists_poly_mem_laurentAnn_inter h1 h2
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  let r₀ : LtDeg N := ⟨(N : ℤ) - 1, by omega, by omega⟩
  have hmode_eq : ∀ {a b : ℤ} (ha : (N : ℤ) ≤ a) (hb : (N : ℤ) ≤ b),
      a = b → gGeModeFun N ψ a ha = gGeModeFun N ψ b hb := by
    rintro a b ha hb rfl; rfl
  refine isReducible_of_whittakerVector_mode_poly (gGe N) ψ (isCompl_gLtSubmodule_gGe N)
    (gLtBasis N) (gGeBasis N) r₀ P.natDegree hdeg (fun j ↦ P.coeff j)
    (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) ?_
  rintro ⟨y, hy⟩
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i, hi, k, hiN, rfl⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
    have hcoeff_eq : ψ.apply ⟨D i hi k, D_mem_gGe hi hiN k⟩ =
        gGeModeFun N ψ i hiN (LaurentPolynomial.T k) :=
      (gGeModeFun_T N ψ i hiN k).symm
    have h0_term :
        (UniversalEnvelopingAlgebra.ι ℂ (D i hi k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ i hiN (LaurentPolynomial.T k))) •
          whittakerGen (gGe N) ψ = 0 := by
      have hact0 := whittakerGen_mem_whittakerSpace (gGe N) ψ ⟨D i hi k, D_mem_gGe hi hiN k⟩
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact0
      rw [sub_smul, algebraMap_smul, ← hcoeff_eq, hact0, sub_self]
    rw [hcoeff_eq, ← sub_eq_zero,
      ← algebraMap_smul (UniversalEnvelopingAlgebra ℂ LoopWitt)
        (gGeModeFun N ψ i hiN (LaurentPolynomial.T k)),
      ← sub_smul, Finset.smul_sum]
    have hterm_j : ∀ j ∈ Finset.range (P.natDegree + 1),
        (UniversalEnvelopingAlgebra.ι ℂ (D i hi k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ i hiN (LaurentPolynomial.T k))) •
          (P.coeff j •
            (UniversalEnvelopingAlgebra.ι ℂ ((gLtBasis N ⟨r₀, (j : ℤ)⟩ : LoopWitt)) •
              whittakerGen (gGe N) ψ)) =
          (P.coeff j * (((N : ℤ) - 1 - i : ℂ) *
            gGeModeFun N ψ (i + ((N : ℤ) - 1)) (by omega)
              (LaurentPolynomial.T (k + (j : ℤ))))) •
            whittakerGen (gGe N) ψ := by
      intro j _
      let d_sum : ℤ := i + ((N : ℤ) - 1)
      have hge_m1 : -1 ≤ d_sum := by dsimp [d_sum]; omega
      have hD_mem : D d_sum hge_m1 (k + (j : ℤ)) ∈ gGe N :=
        D_mem_gGe hge_m1 (by dsimp [d_sum]; omega) _
      have hact :=
        whittakerGen_mem_whittakerSpace (gGe N) ψ ⟨D d_sum hge_m1 (k + (j : ℤ)), hD_mem⟩
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
      rw [smul_comm, ← mul_smul, coe_gLtBasis, sub_algebraMap_mul_ι, add_smul, mul_smul]
      change P.coeff j •
        (UniversalEnvelopingAlgebra.ι ℂ (D ((N : ℤ) - 1) (by omega) (j : ℤ)) •
            ((UniversalEnvelopingAlgebra.ι ℂ (D i hi k) -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
                (gGeModeFun N ψ i hiN (LaurentPolynomial.T k))) •
              whittakerGen (gGe N) ψ) +
          UniversalEnvelopingAlgebra.ι ℂ
            ⁅D i hi k, D ((N : ℤ) - 1) (by omega) (j : ℤ)⁆ • whittakerGen (gGe N) ψ) = _
      rw [h0_term, smul_zero, zero_add, lie_D]
      split_ifs with hnm
      · rw [← Int.cast_smul_eq_zsmul ℂ]
        change P.coeff j • ((UniversalEnvelopingAlgebra.ι ℂ)
            ((((N : ℤ) - 1 - i : ℤ) : ℂ) • D d_sum hge_m1 (k + (j : ℤ))) •
            whittakerGen (gGe N) ψ) = _
        rw [map_smul, smul_assoc, hact, gGeModeFun_T, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
      · exact absurd hge_m1 hnm
    rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_smul]
    have hsum0 :
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * (((N : ℤ) - 1 - i : ℂ) *
            gGeModeFun N ψ (i + ((N : ℤ) - 1)) (by omega)
              (LaurentPolynomial.T (k + (j : ℤ))))) = 0 := by
      have hP_toL : Polynomial.toLaurent P =
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • LaurentPolynomial.T (j : ℤ) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
          LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
      have hact_P :
          (laurentAct (Polynomial.toLaurent P)
              (gGeModeFun N ψ (i + ((N : ℤ) - 1)) (by omega))) (LaurentPolynomial.T k) = 0 := by
        by_cases hi1 : i = (N : ℤ)
        · rw [hmode_eq (by omega) (by omega) (by omega : i + ((N : ℤ) - 1) = 2 * (N : ℤ) - 1)]
          rw [mem_laurentAnn_iff.mp hP₁, LinearMap.zero_apply]
        · by_cases hi2 : i = (N : ℤ) + 1
          · rw [hmode_eq (by omega) (by omega) (by omega : i + ((N : ℤ) - 1) = 2 * (N : ℤ))]
            rw [mem_laurentAnn_iff.mp hP₂, LinearMap.zero_apply]
          · have hge2N1 : 2 * (N : ℤ) + 1 ≤ i + ((N : ℤ) - 1) := by omega
            rw [gGeModeFun_eq_zero_of_ge_two_mul_add_one hN ψ hge2N1, laurentAct_map_zero,
              LinearMap.zero_apply]
      calc
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * (((N : ℤ) - 1 - i : ℂ) *
            gGeModeFun N ψ (i + ((N : ℤ) - 1)) (by omega)
              (LaurentPolynomial.T (k + (j : ℤ))))) =
          ((N : ℤ) - 1 - i : ℂ) *
            (laurentAct (Polynomial.toLaurent P)
              (gGeModeFun N ψ (i + ((N : ℤ) - 1)) (by omega))) (LaurentPolynomial.T k) := by
            rw [hP_toL]
            induction Finset.range (P.natDegree + 1) using Finset.induction_on with
            | empty => simp
            | insert j s hj ihs =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentAct_add, laurentAct_smul,
                LinearMap.add_apply, LinearMap.smul_apply, laurentAct_T_apply_T,
                smul_eq_mul, ihs]
              ring
        _ = 0 := by rw [hact_P, mul_zero]
    rw [hsum0, zero_smul]
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
    have hx0 : (⟨0, Submodule.zero_mem _⟩ : gGe N) = 0 := rfl
    rw [hx0, ψ.apply_zero]
    simp
  | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih₁ ih₂ ⊢
    have hxadd : (⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂⟩ : gGe N) =
        ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
    rw [hxadd, ψ.apply_add]
    change UniversalEnvelopingAlgebra.ι ℂ (y₁ + y₂) • _ =
      (ψ.apply ⟨y₁, hy₁⟩ + ψ.apply ⟨y₂, hy₂⟩) • _
    rw [map_add, add_smul, add_smul, ih₁, ih₂]
  | smul c y₁ hy₁ ih =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih ⊢
    have hxsmul : (⟨c • y₁, Submodule.smul_mem _ c hy₁⟩ : gGe N) =
        c • ⟨y₁, hy₁⟩ := rfl
    rw [hxsmul, ψ.apply_smul]
    change UniversalEnvelopingAlgebra.ι ℂ (c • y₁) • _ = (c • ψ.apply ⟨y₁, hy₁⟩) • _
    rw [map_smul, smul_assoc, smul_assoc, ih]

/-- **Proposition 3.10**: let $\psi_{2N-1}, \psi_{2N} \in
\mathcal{E}$. For any $f_1, \dots, f_s \in \mathrm{Ann}(\psi_{2N-1}) \cap \mathrm{Ann}(\psi_{2N})$,
we have $\prod_{j=1}^s \mathrm{D}(N-1, f_j) v_\psi \in W(\mathfrak{g}_{\ge N}, \psi)_\psi$. -/
theorem prod_DPoly_mem_whittakerSpace_gGe {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (fs : List (LaurentPolynomial ℂ))
    (hfs : ∀ f ∈ fs,
      f ∈ laurentAnn (gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega)) ∧
      f ∈ laurentAnn (gGeModeFun N ψ (2 * (N : ℤ)) (by omega))) :
    ((fs.map fun f ↦
        UniversalEnvelopingAlgebra.ι ℂ (DPoly ((N : ℤ) - 1) (by omega) f)).prod) •
      whittakerGen (gGe N) ψ ∈
      whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) := by
  have hmode_eq : ∀ {a b : ℤ} (ha : (N : ℤ) ≤ a) (hb : (N : ℤ) ≤ b),
      a = b → gGeModeFun N ψ a ha = gGeModeFun N ψ b hb := by
    rintro a b ha hb rfl; rfl
  have hDPoly_gGe : ∀ (m : ℤ) (hmN : (N : ℤ) ≤ m) (g : LaurentPolynomial ℂ),
      DPoly m (by omega) g ∈ gGe N := by
    intro m hmN g
    rw [laurent_eq_sum_coeff g]
    induction g.coeff.support using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, DPoly_zero]
      exact (gGe N).zero_mem
    | insert r s hr ih =>
      rw [Finset.sum_insert hr, DPoly_add, DPoly_smul, DPoly_T]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (g.coeff r) (D_mem_gGe (by omega) hmN r)) ih
  have hψ_DPoly : ∀ (m : ℤ) (hmN : (N : ℤ) ≤ m) (g : LaurentPolynomial ℂ),
      ψ.apply ⟨DPoly m (by omega) g, hDPoly_gGe m hmN g⟩ =
        gGeModeFun N ψ m hmN g := by
    intro m hmN g
    have hmem : (∑ r ∈ g.coeff.support, g.coeff r • D m (by omega) r) =
        DPoly m (by omega) g := by
      conv_rhs => rw [laurent_eq_sum_coeff g]
      induction g.coeff.support using Finset.induction_on with
      | empty => simp [DPoly_zero]
      | insert r s hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, DPoly_add, DPoly_smul, DPoly_T, ih]
    have hsub :
        (⟨DPoly m (by omega) g, hDPoly_gGe m hmN g⟩ : gGe N) =
          ∑ r ∈ g.coeff.support,
            g.coeff r • ⟨D m (by omega) r, D_mem_gGe (by omega) hmN r⟩ := by
      ext1
      have hcoe : ((∑ r ∈ g.coeff.support,
          g.coeff r • ⟨D m (by omega) r, D_mem_gGe (by omega) hmN r⟩ : gGe N) : LoopWitt) =
          ∑ r ∈ g.coeff.support, g.coeff r • D m (by omega) r := by
        induction g.coeff.support using Finset.induction_on with
        | empty => simp
        | insert r s hr ih => simp [Finset.sum_insert hr]
      rw [hcoe, hmem]
    rw [hsub]
    change ψ (∑ r ∈ g.coeff.support,
      g.coeff r • ⟨D m (by omega) r, D_mem_gGe (by omega) hmN r⟩) = _
    rw [map_sum]
    conv_rhs => rw [laurent_eq_sum_coeff g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, gGeModeFun_T]
    rfl
  induction fs with
  | nil =>
    simpa using whittakerGen_mem_whittakerSpace (gGe N) ψ
  | cons f₁ rest ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_smul]
    have hrest := ih (fun f hf ↦ hfs f (List.mem_cons_of_mem f₁ hf))
    obtain ⟨hf₁_1, hf₁_2⟩ := hfs f₁ (List.mem_cons_self ..)
    rintro ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨n, hn, k, hnN, rfl⟩
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
      have hcoeff_eq : ψ.apply ⟨D n hn k, D_mem_gGe hn hnN k⟩ =
          gGeModeFun N ψ n hnN (LaurentPolynomial.T k) :=
        (gGeModeFun_T N ψ n hnN k).symm
      rw [hcoeff_eq, ← sub_eq_zero,
        ← algebraMap_smul (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gGeModeFun N ψ n hnN (LaurentPolynomial.T k)),
        ← sub_smul, ← mul_smul, sub_algebraMap_mul_ι, add_smul, mul_smul]
      have h1 :
          (UniversalEnvelopingAlgebra.ι ℂ (D n hn k) -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
                (gGeModeFun N ψ n hnN (LaurentPolynomial.T k))) •
            ((rest.map fun f ↦
              UniversalEnvelopingAlgebra.ι ℂ (DPoly ((N : ℤ) - 1) (by omega) f)).prod •
              whittakerGen (gGe N) ψ) = 0 := by
        rw [sub_smul, algebraMap_smul, ← hcoeff_eq, sub_eq_zero]
        have hact0 := hrest ⟨D n hn k, D_mem_gGe hn hnN k⟩
        rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact0
        exact hact0
      rw [h1, smul_zero, zero_add]
      change UniversalEnvelopingAlgebra.ι ℂ
          ⁅D n hn k, DPoly ((N : ℤ) - 1) (by omega) f₁⁆ • _ = 0
      rw [lie_D_DPoly n hn k ((N : ℤ) - 1) (by omega) (by omega) f₁,
        ← Int.cast_smul_eq_zsmul ℂ, map_smul, smul_assoc]
      let d_sum : ℤ := n + ((N : ℤ) - 1)
      have hd_ge : (N : ℤ) ≤ d_sum := by dsimp [d_sum]; omega
      have hact_rest := hrest ⟨DPoly d_sum (by omega) (LaurentPolynomial.T k * f₁),
        hDPoly_gGe d_sum hd_ge _⟩
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact_rest
      rw [hact_rest, hψ_DPoly d_sum hd_ge]
      have hvanish :
          gGeModeFun N ψ d_sum (by omega) (LaurentPolynomial.T k * f₁) = 0 := by
        have hact_f₁ :
            gGeModeFun N ψ d_sum (by omega) (LaurentPolynomial.T k * f₁) =
              (laurentAct f₁ (gGeModeFun N ψ d_sum (by omega))) (LaurentPolynomial.T k) := by
          rw [mul_comm, laurentAct_apply]
        rw [hact_f₁]
        by_cases hn1 : n = (N : ℤ)
        · rw [hmode_eq (by omega) (by omega) (by dsimp [d_sum]; omega : d_sum = 2 * (N : ℤ) - 1)]
          rw [mem_laurentAnn_iff.mp hf₁_1, LinearMap.zero_apply]
        · by_cases hn2 : n = (N : ℤ) + 1
          · rw [hmode_eq (by omega) (by omega) (by dsimp [d_sum]; omega : d_sum = 2 * (N : ℤ))]
            rw [mem_laurentAnn_iff.mp hf₁_2, LinearMap.zero_apply]
          · have hge2N1 : 2 * (N : ℤ) + 1 ≤ d_sum := by dsimp [d_sum]; omega
            rw [gGeModeFun_eq_zero_of_ge_two_mul_add_one hN ψ hge2N1, laurentAct_map_zero,
              LinearMap.zero_apply]
      rw [hvanish, zero_smul, smul_zero]
    | zero =>
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
      have hx0 : (⟨0, Submodule.zero_mem _⟩ : gGe N) = 0 := rfl
      rw [hx0, ψ.apply_zero]
      simp
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih₁ ih₂ ⊢
      have hxadd : (⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂⟩ : gGe N) =
          ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
      rw [hxadd, ψ.apply_add]
      change UniversalEnvelopingAlgebra.ι ℂ (y₁ + y₂) • _ =
        (ψ.apply ⟨y₁, hy₁⟩ + ψ.apply ⟨y₂, hy₂⟩) • _
      rw [map_add, add_smul, add_smul, ih₁, ih₂]
    | smul c y₁ hy₁ ih =>
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih ⊢
      have hxsmul : (⟨c • y₁, Submodule.smul_mem _ c hy₁⟩ : gGe N) =
          c • ⟨y₁, hy₁⟩ := rfl
      rw [hxsmul, ψ.apply_smul]
      change UniversalEnvelopingAlgebra.ι ℂ (c • y₁) • _ = (c • ψ.apply ⟨y₁, hy₁⟩) • _
      rw [map_smul, smul_assoc, smul_assoc, ih]

end Papers.arxiv_2509_24574
