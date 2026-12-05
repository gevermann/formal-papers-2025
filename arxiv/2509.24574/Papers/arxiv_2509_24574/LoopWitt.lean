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

public import Mathlib.Algebra.Lie.Loop
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import PaperLib.RingTheory.LaurentSeries.Virasoro
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# The Loop Witt Lie Algebra and PBW Monomial Ordering

Constructs the polynomial Witt Lie algebra $\mathcal{W} = \mathrm{Der}(\mathbb{C}[t])$ as the
Lie subalgebra of `FormalWitt ℂ` spanned by $\{\mathrm{d}_n \mid n \ge -1\}$, the loop Witt Lie
algebra $\mathfrak{g} = \mathcal{W} \otimes \mathbb{C}[t, t^{-1}]$ via `LieAlgebra.loopAlgebra`,
the subalgebras $\mathfrak{g}_{\ge N}$ and $\mathfrak{g}_{-1}$ with their complementary
submodules, and the PBW monomial invariants and principal lexicographic order $\succ$.

## Main declarations

* `Papers.arxiv_2509_24574.WittIndex`, `Papers.arxiv_2509_24574.wittSubalgebra`,
  `Papers.arxiv_2509_24574.wittGen`, `Papers.arxiv_2509_24574.wittBasis`: the polynomial Witt
  Lie algebra $\mathcal{W}$ and its basis $\{\mathrm{d}_n \mid n \ge -1\}$.
* `Papers.arxiv_2509_24574.LoopWitt`, `Papers.arxiv_2509_24574.D`,
  `Papers.arxiv_2509_24574.DPoly`, `Papers.arxiv_2509_24574.lie_D`: the loop Witt Lie algebra
  $\mathfrak{g} = \mathcal{W} \otimes \mathcal{A}$ and its bracket formulas.
* `Papers.arxiv_2509_24574.gGe`, `Papers.arxiv_2509_24574.gLtSubmodule`,
  `Papers.arxiv_2509_24574.gNegOne`, `Papers.arxiv_2509_24574.gGeZeroSubmodule`: the
  subalgebras $\mathfrak{g}_{\ge N}$ and $\mathfrak{g}_{-1}$ and their complementary submodules.
* `Papers.arxiv_2509_24574.PBWMode`, `Papers.arxiv_2509_24574.lthAt`,
  `Papers.arxiv_2509_24574.lth`, `Papers.arxiv_2509_24574.degSeq`,
  `Papers.arxiv_2509_24574.modeSeq`, `Papers.arxiv_2509_24574.degSet`,
  `Papers.arxiv_2509_24574.modeSetAt`, `Papers.arxiv_2509_24574.modeSet`,
  `Papers.arxiv_2509_24574.pbwGt`: the PBW monomial invariants and principal lexicographic
  order $\succ$.

## Source correspondence

Corresponds to Section 2.2 (lines 297–337), Section 3 (lines 381–450), and Section 4
(lines 775–819) of `Whittaker-mod-Li-Tan-Wang.tex`
(`arXiv:2509.24574v1`).
-/

public section

namespace Papers.arxiv_2509_24574

open scoped TensorProduct LaurentPolynomial

/-! ### 1. The Polynomial Witt Lie Algebra $\mathcal{W}$ -/

/-- Index set $\{n \in \mathbb{Z} \mid -1 \le n\}$ for the standard basis of
$\mathcal{W} = \mathrm{Der}(\mathbb{C}[t])$. -/
abbrev WittIndex := {n : ℤ // -1 ≤ n}

/-- Linear independence of the Witt generators $\{\mathrm{d}_n = -L_n \mid n \ge -1\}$ in
`FormalWitt ℂ`. -/
lemma formalWitt_gen_linearIndependent :
    LinearIndependent ℂ (fun i : WittIndex ↦ -FormalWitt.gen ℂ i.1) := by
  rw [linearIndependent_iff]
  intro l hl
  ext i
  have hc := congrArg (fun f : FormalWitt ℂ ↦ f.toLaurent.coeff (i.1 + 1)) hl
  have hsum : ∀ (s : Finset WittIndex) (f : WittIndex → FormalWitt ℂ),
      (∑ a ∈ s, f a).toLaurent.coeff (i.1 + 1) =
        ∑ a ∈ s, (f a).toLaurent.coeff (i.1 + 1) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [FormalWitt.toLaurent_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FormalWitt.toLaurent_add, HahnSeries.coeff_add, ih,
        Finset.sum_insert ha]
  have hterm : ∀ a : WittIndex,
      (l a • -FormalWitt.gen ℂ a.1).toLaurent.coeff (i.1 + 1) =
        l a * (HahnSeries.single (a.1 + 1) (1 : ℂ)).coeff (i.1 + 1) := by
    intro a
    rw [← neg_one_smul ℂ (FormalWitt.gen ℂ a.1), smul_smul, FormalWitt.toLaurent_smul,
      HahnSeries.coeff_smul, smul_eq_mul, FormalWitt.toLaurent_gen, HahnSeries.coeff_neg]
    ring
  rw [Finsupp.linearCombination_apply, Finsupp.sum, FormalWitt.toLaurent_zero,
    HahnSeries.coeff_zero, hsum, Finset.sum_congr rfl fun a _ ↦ hterm a] at hc
  by_cases hi : i ∈ l.support
  · rw [Finset.sum_eq_single i] at hc
    · simp only [HahnSeries.coeff_single_same, mul_one] at hc
      exact hc
    · intro j _ hji
      have hne : j.1 + 1 ≠ i.1 + 1 := fun h ↦ hji (Subtype.ext (by omega))
      rw [HahnSeries.coeff_single_of_ne hne.symm, mul_zero]
    · intro hni; exact absurd hi hni
  · exact Finsupp.notMem_support_iff.mp hi

/-- The polynomial Witt Lie algebra $\mathcal{W} = \mathrm{Der}(\mathbb{C}[t])$, realized as the
Lie subalgebra of `FormalWitt ℂ` spanned by $\{\mathrm{d}_n = t^{n+1}\frac{\mathrm{d}}{\mathrm{d}t}
\mid n \ge -1\}$. -/
@[expose] noncomputable def wittSubalgebra : LieSubalgebra ℂ (FormalWitt ℂ) where
  __ := Submodule.span ℂ (Set.range fun i : WittIndex ↦ -FormalWitt.gen ℂ i.1)
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hu with ⟨⟨n, hn⟩, rfl⟩
        rcases hv with ⟨⟨m, hm⟩, rfl⟩
        change ⁅-FormalWitt.gen ℂ n, -FormalWitt.gen ℂ m⁆ ∈
          Submodule.span ℂ (Set.range fun i : WittIndex ↦ -FormalWitt.gen ℂ i.1)
        rw [neg_lie, lie_neg, neg_neg, FormalWitt.lie_gen]
        by_cases hnm : n + m = -2
        · have hmn : n - m = 0 := by omega
          rw [hmn, zero_smul]
          exact Submodule.zero_mem _
        · have hge : -1 ≤ n + m := by omega
          have hsub : (n - m : ℤ) • FormalWitt.gen ℂ (n + m) =
              ((m - n : ℤ) : ℂ) • (-FormalWitt.gen ℂ (n + m)) := by
            rw [← Int.cast_smul_eq_zsmul ℂ (n - m), smul_neg, ← neg_smul]
            congr 1
            push_cast
            ring
          rw [hsub]
          exact Submodule.smul_mem (Submodule.span ℂ _) ((m - n : ℤ) : ℂ)
            (Submodule.subset_span (Set.mem_range_self (⟨n + m, hge⟩ : WittIndex)))
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

/-- The standard generator $\mathrm{d}_n = t^{n+1}\frac{\mathrm{d}}{\mathrm{d}t} \in \mathcal{W}$
for $n \ge -1$. -/
@[expose] noncomputable def wittGen (n : ℤ) (hn : -1 ≤ n) : wittSubalgebra :=
  ⟨-FormalWitt.gen ℂ n, Submodule.subset_span (Set.mem_range_self (⟨n, hn⟩ : WittIndex))⟩

@[simp]
lemma coe_wittGen (n : ℤ) (hn : -1 ≤ n) :
    (wittGen n hn : FormalWitt ℂ) = -FormalWitt.gen ℂ n := rfl

/-- Lie bracket of standard Witt generators: `⁅d_n, d_m⁆ = (m - n) • d_{n + m}` when
`-1 ≤ n + m`, and `0` when `n = m = -1`. -/
@[simp]
theorem lie_wittGen (n : ℤ) (hn : -1 ≤ n) (m : ℤ) (hm : -1 ≤ m) :
    ⁅wittGen n hn, wittGen m hm⁆ =
      if hnm : -1 ≤ n + m then (m - n) • wittGen (n + m) hnm else 0 := by
  apply Subtype.ext
  split_ifs with hnm
  · change ⁅-FormalWitt.gen ℂ n, -FormalWitt.gen ℂ m⁆ =
      (m - n : ℤ) • (-FormalWitt.gen ℂ (n + m))
    rw [neg_lie, lie_neg, neg_neg, FormalWitt.lie_gen, smul_neg, ← neg_smul, neg_sub]
  · have hnm' : n - m = 0 := by omega
    change ⁅-FormalWitt.gen ℂ n, -FormalWitt.gen ℂ m⁆ = 0
    rw [neg_lie, lie_neg, neg_neg, FormalWitt.lie_gen, hnm', zero_smul]

/-- Canonical `ℂ`-basis $\{\mathrm{d}_n \mid n \ge -1\}$ of $\mathcal{W}$. -/
noncomputable def wittBasis : Module.Basis WittIndex ℂ wittSubalgebra :=
  Module.Basis.span formalWitt_gen_linearIndependent

@[simp]
theorem wittBasis_apply (i : WittIndex) : wittBasis i = wittGen i.1 i.2 := by
  apply Subtype.ext
  exact congrArg Subtype.val (Module.Basis.span_apply formalWitt_gen_linearIndependent i)

/-! ### 2. The Loop Witt Lie Algebra $\mathfrak{g} = \mathcal{W} \otimes \mathcal{A}$ -/

/-- The loop Witt Lie algebra
$\mathfrak{g} = \mathcal{W} \otimes_{\mathbb{C}} \mathbb{C}[t, t^{-1}]$. -/
abbrev LoopWitt := LieAlgebra.loopAlgebra ℂ ℤ wittSubalgebra

/-- Canonical `ℂ`-basis of $\mathfrak{g}$ indexed by `WittIndex × ℤ`. -/
noncomputable def loopWittBasis : Module.Basis (WittIndex × ℤ) ℂ LoopWitt :=
  ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct wittBasis).reindex (Equiv.prodComm ℤ WittIndex)

/-- The basis element $\mathrm{D}(n, k) = \mathrm{d}_n \otimes t^k \in \mathfrak{g}$
for $n \ge -1$ and $k \in \mathbb{Z}$. -/
@[expose] noncomputable def D (n : ℤ) (hn : -1 ≤ n) (k : ℤ) : LoopWitt :=
  AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] wittGen n hn

@[simp]
theorem loopWittBasis_apply (p : WittIndex × ℤ) :
    loopWittBasis p = D p.1.1 p.1.2 p.2 := by
  rw [loopWittBasis, Module.Basis.reindex_apply]
  change ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct wittBasis) (p.2, p.1) = D p.1.1 p.1.2 p.2
  rw [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, wittBasis_apply]
  rfl

/-- For $f \in \mathbb{C}[t, t^{-1}]$ and $n \ge -1$,
$\mathrm{D}(n, f) = \mathrm{d}_n \otimes f$. -/
@[expose] noncomputable def DPoly (n : ℤ) (hn : -1 ≤ n) (f : ℂ[T;T⁻¹]) : LoopWitt :=
  (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] wittGen n hn

theorem DPoly_T (n : ℤ) (hn : -1 ≤ n) (k : ℤ) :
    DPoly n hn (LaurentPolynomial.T k) = D n hn k := rfl

@[simp]
theorem DPoly_zero (n : ℤ) (hn : -1 ≤ n) : DPoly n hn 0 = 0 := by
  simp [DPoly]

@[simp]
theorem DPoly_add (n : ℤ) (hn : -1 ≤ n) (f g : ℂ[T;T⁻¹]) :
    DPoly n hn (f + g) = DPoly n hn f + DPoly n hn g := by
  simp [DPoly, TensorProduct.add_tmul]

@[simp]
theorem DPoly_smul (n : ℤ) (hn : -1 ≤ n) (c : ℂ) (f : ℂ[T;T⁻¹]) :
    DPoly n hn (c • f) = c • DPoly n hn f := by
  simp [DPoly, TensorProduct.smul_tmul']

private lemma tmul_zsmul_loopWitt (p : AddMonoidAlgebra ℂ ℤ) (z : ℤ) (w : wittSubalgebra) :
    p ⊗ₜ[ℂ] (z • w) = z • (p ⊗ₜ[ℂ] w) := by
  rw [← Int.cast_smul_eq_zsmul ℂ z w, ← Int.cast_smul_eq_zsmul ℂ z (p ⊗ₜ[ℂ] w),
    TensorProduct.tmul_smul]

/-- Lie bracket in $\mathfrak{g}$: `⁅D(n, k), D(m, l)⁆ = (m - n) • D(n + m, k + l)` when
`-1 ≤ n + m`, and `0` when `n = m = -1`. -/
@[simp]
theorem lie_D (n : ℤ) (hn : -1 ≤ n) (k : ℤ) (m : ℤ) (hm : -1 ≤ m) (l : ℤ) :
    ⁅D n hn k, D m hm l⁆ =
      if hnm : -1 ≤ n + m then (m - n) • D (n + m) hnm (k + l) else 0 := by
  simp only [D, LieAlgebra.ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single,
    mul_one, lie_wittGen]
  split_ifs with hnm
  · exact tmul_zsmul_loopWitt _ _ _
  · simp

/-- Lie bracket of $\mathrm{D}(n, k)$ with $\mathrm{D}(m, f)$ when `-1 ≤ n + m`. -/
theorem lie_D_DPoly (n : ℤ) (hn : -1 ≤ n) (k : ℤ) (m : ℤ) (hm : -1 ≤ m) (hnm : -1 ≤ n + m)
    (f : ℂ[T;T⁻¹]) :
    ⁅D n hn k, DPoly m hm f⁆ =
      (m - n) • DPoly (n + m) hnm (LaurentPolynomial.T k * f) := by
  change ⁅AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] wittGen n hn,
    (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] wittGen m hm⁆ = _
  rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_wittGen]
  split_ifs
  exact tmul_zsmul_loopWitt _ _ _

/-! ### 3. Subalgebras $\mathfrak{g}_{\ge N}$ and $\mathfrak{g}_{-1}$ and Complements -/

private lemma isCompl_basis_span_compl {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (s : Set ι) :
    IsCompl (Submodule.span ℂ (b '' s)) (Submodule.span ℂ (b '' sᶜ)) := by
  classical
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      rw [Finsupp.mem_span_image_iff_linearCombination] at hx₁ hx₂
      rcases hx₁ with ⟨l₁, hl₁, rfl⟩
      rcases hx₂ with ⟨l₂, hl₂, heq⟩
      have h12 : l₁ = l₂ := b.linearIndependent heq.symm
      subst h12
      have hzero : l₁ = 0 := by
        ext i
        by_cases hi : i ∈ l₁.support
        · exact absurd (hl₁ hi) (hl₂ hi)
        · exact Finsupp.notMem_support_iff.mp hi
      simp [hzero]
    · rintro rfl; simp
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

/-- The Lie subalgebra $\mathfrak{g}_{\ge N} = \bigoplus_{n \ge N} \mathrm{d}_n \otimes \mathcal{A}$
for $N \ge 1$. -/
@[expose] noncomputable def gGe (N : ℕ) : LieSubalgebra ℂ LoopWitt where
  __ := Submodule.span ℂ
    {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), (N : ℤ) ≤ n ∧ x = D n hn k}
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hu with ⟨n, hn, k, hnN, rfl⟩
        rcases hv with ⟨m, hm, l, hmN, rfl⟩
        rw [lie_D]
        split_ifs with hnm
        · have hmem : D (n + m) hnm (k + l) ∈
              {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), (N : ℤ) ≤ n ∧ x = D n hn k} :=
            ⟨n + m, hnm, k + l, by omega, rfl⟩
          rw [← Int.cast_smul_eq_zsmul ℂ (m - n)]
          exact Submodule.smul_mem (Submodule.span ℂ _) ((m - n : ℤ) : ℂ)
            (Submodule.subset_span hmem)
        · exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

lemma D_mem_gGe {N : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnN : (N : ℤ) ≤ n) (k : ℤ) :
    D n hn k ∈ gGe N :=
  Submodule.subset_span ⟨n, hn, k, hnN, rfl⟩

/-- The complementary submodule $\mathfrak{g}_{< N} = \bigoplus_{-1 \le n \le N - 1} \mathrm{d}_n
\otimes \mathcal{A}$ in $\mathfrak{g}$. -/
@[expose] noncomputable def gLtSubmodule (N : ℕ) : Submodule ℂ LoopWitt :=
  Submodule.span ℂ
    {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), n < (N : ℤ) ∧ x = D n hn k}

lemma D_mem_gLtSubmodule {N : ℕ} {n : ℤ} (hn : -1 ≤ n) (hnN : n < (N : ℤ)) (k : ℤ) :
    D n hn k ∈ gLtSubmodule N :=
  Submodule.subset_span ⟨n, hn, k, hnN, rfl⟩

/-- $\mathfrak{g} = \mathfrak{g}_{< N} \oplus \mathfrak{g}_{\ge N}$ as `ℂ`-submodules. -/
theorem isCompl_gLtSubmodule_gGe (N : ℕ) :
    IsCompl (gLtSubmodule N) (gGe N : Submodule ℂ LoopWitt) := by
  let s : Set (WittIndex × ℤ) := {p | p.1.1 < (N : ℤ)}
  have hlt : gLtSubmodule N = Submodule.span ℂ (loopWittBasis '' s) := by
    apply le_antisymm
    · rw [gLtSubmodule, Submodule.span_le]
      rintro _ ⟨n, hn, k, hnN, rfl⟩
      exact Submodule.subset_span ⟨(⟨n, hn⟩, k), hnN, loopWittBasis_apply _⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨n, hn⟩, k⟩, hnN, rfl⟩
      rw [loopWittBasis_apply]
      exact D_mem_gLtSubmodule hn hnN k
  have hge : (gGe N : Submodule ℂ LoopWitt) = Submodule.span ℂ (loopWittBasis '' sᶜ) := by
    apply le_antisymm
    · change Submodule.span ℂ _ ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨n, hn, k, hnN, rfl⟩
      exact Submodule.subset_span ⟨(⟨n, hn⟩, k), not_lt.mpr hnN, loopWittBasis_apply _⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨n, hn⟩, k⟩, hnN, rfl⟩
      rw [loopWittBasis_apply]
      exact D_mem_gGe hn (not_lt.mp hnN) k
  rw [hlt, hge]
  exact isCompl_basis_span_compl loopWittBasis s

/-- The commutative Lie subalgebra $\mathfrak{g}_{-1} = \mathrm{d}_{-1} \otimes \mathcal{A}$
of $\mathfrak{g}$. -/
@[expose] noncomputable def gNegOne : LieSubalgebra ℂ LoopWitt where
  __ := Submodule.span ℂ {x : LoopWitt | ∃ k : ℤ, x = D (-1) (by omega) k}
  lie_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hu with ⟨k, rfl⟩
        rcases hv with ⟨l, rfl⟩
        rw [lie_D]
        simp
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

lemma D_negOne_mem_gNegOne (k : ℤ) : D (-1) (by omega) k ∈ gNegOne :=
  Submodule.subset_span ⟨k, rfl⟩

/-- The complementary submodule $\mathfrak{g}_{\ge 0} = \bigoplus_{n \ge 0} \mathrm{d}_n
\otimes \mathcal{A}$ in $\mathfrak{g}$. -/
@[expose] noncomputable def gGeZeroSubmodule : Submodule ℂ LoopWitt :=
  Submodule.span ℂ
    {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), 0 ≤ n ∧ x = D n hn k}

lemma gGeZeroSubmodule_def :
    gGeZeroSubmodule = Submodule.span ℂ
      {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), 0 ≤ n ∧ x = D n hn k} := rfl

lemma D_mem_gGeZeroSubmodule {n : ℤ} (hn : -1 ≤ n) (hn0 : 0 ≤ n) (k : ℤ) :
    D n hn k ∈ gGeZeroSubmodule :=
  Submodule.subset_span ⟨n, hn, k, hn0, rfl⟩

/-- $\mathfrak{g} = \mathfrak{g}_{\ge 0} \oplus \mathfrak{g}_{-1}$ as `ℂ`-submodules. -/
theorem isCompl_gGeZeroSubmodule_gNegOne :
    IsCompl gGeZeroSubmodule (gNegOne : Submodule ℂ LoopWitt) := by
  let s : Set (WittIndex × ℤ) := {p | 0 ≤ p.1.1}
  have hge0 : gGeZeroSubmodule = Submodule.span ℂ (loopWittBasis '' s) := by
    apply le_antisymm
    · rw [gGeZeroSubmodule, Submodule.span_le]
      rintro _ ⟨n, hn, k, hn0, rfl⟩
      exact Submodule.subset_span ⟨(⟨n, hn⟩, k), hn0, loopWittBasis_apply _⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨n, hn⟩, k⟩, hn0, rfl⟩
      rw [loopWittBasis_apply]
      exact D_mem_gGeZeroSubmodule hn hn0 k
  have hneg1 : (gNegOne : Submodule ℂ LoopWitt) = Submodule.span ℂ (loopWittBasis '' sᶜ) := by
    apply le_antisymm
    · change Submodule.span ℂ _ ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨(⟨-1, by omega⟩, k), by simp [s], loopWittBasis_apply _⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨n, hn⟩, k⟩, hn0, rfl⟩
      have hneq : n = -1 := by simp [s] at hn0; omega
      subst hneq
      rw [loopWittBasis_apply]
      exact D_negOne_mem_gNegOne k
  rw [hge0, hneg1]
  exact isCompl_basis_span_compl loopWittBasis s

/-! ### 4. PBW Monomial Invariants and Principal Lexicographic Order $\succ$ -/

/-- Index pair `(deg, mode)` for PBW basis generators $\mathrm{D}(\mathrm{deg}, \mathrm{mode})$,
ordered so that larger `deg` comes first (smaller in `≤`), and for equal `deg`, larger `mode`
comes first. Sorting in ascending `≤` order reproduces the paper's decreasing monomial order. -/
@[ext]
structure PBWMode (R : Type*) where
  /-- Degree index `r ∈ R`. -/
  deg : R
  /-- Laurent mode index `k ∈ ℤ`. -/
  mode : ℤ
  deriving DecidableEq

instance {R : Type*} [LinearOrder R] : LE (PBWMode R) where
  le a b := b.deg < a.deg ∨ (a.deg = b.deg ∧ b.mode ≤ a.mode)

instance {R : Type*} [LinearOrder R] : LT (PBWMode R) where
  lt a b := b.deg < a.deg ∨ (a.deg = b.deg ∧ b.mode < a.mode)

noncomputable instance {R : Type*} [LinearOrder R] : LinearOrder (PBWMode R) where
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h4 h2⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · exact absurd (lt_trans h1 h3) (lt_irrefl _)
    · rw [h3] at h1; exact absurd h1 (lt_irrefl _)
    · rw [h1] at h3; exact absurd h3 (lt_irrefl _)
    · exact PBWMode.ext h1 (le_antisymm h4 h2)
  le_total a b := by
    rcases lt_trichotomy b.deg a.deg with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total b.mode a.mode with hm | hm
      · exact Or.inl (Or.inr ⟨h.symm, hm⟩)
      · exact Or.inr (Or.inr ⟨h, hm⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h3 | ⟨h3, _⟩)
        · exact lt_asymm h h3
        · rw [h3] at h; exact lt_irrefl _ h
      · refine ⟨Or.inr ⟨h1, le_of_lt h2⟩, ?_⟩
        rintro (h3 | ⟨_, h4⟩)
        · rw [h1] at h3; exact lt_irrefl _ h3
        · exact not_le_of_gt h2 h4
    · rintro ⟨hab, hnba⟩
      rcases hab with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, lt_of_le_of_ne h2 ?_⟩
        intro heq
        exact hnba (Or.inr ⟨h1.symm, le_of_eq heq.symm⟩)
  toDecidableLE := Classical.decRel _

/-- Strict lexicographical order `a ≻ b` on lists of elements from a `LinearOrder`. -/
@[expose] def listLexGt {α : Type*} [LT α] : List α → List α → Prop
  | x :: xs, y :: ys => y < x ∨ (x = y ∧ listLexGt xs ys)
  | _, _ => False

lemma listLexGt_irrefl {α : Type*} [Preorder α] : ∀ l : List α, ¬ listLexGt l l
  | [], h => h
  | _ :: _, Or.inl h => lt_irrefl _ h
  | _ :: xs, Or.inr ⟨_, h⟩ => listLexGt_irrefl xs h

lemma listLexGt_trans {α : Type*} [Preorder α] :
    ∀ {l₁ l₂ l₃ : List α}, listLexGt l₁ l₂ → listLexGt l₂ l₃ → listLexGt l₁ l₃
  | _ :: _, _ :: _, _ :: _, Or.inl h1, Or.inl h2 => Or.inl (lt_trans h2 h1)
  | _ :: _, _ :: _, _ :: _, Or.inl h1, Or.inr ⟨h2, _⟩ => Or.inl (h2 ▸ h1)
  | _ :: _, _ :: _, _ :: _, Or.inr ⟨h1, _⟩, Or.inl h2 => Or.inl (h1.symm ▸ h2)
  | _ :: _, _ :: _, _ :: _, Or.inr ⟨h1, h1s⟩, Or.inr ⟨h2, h2s⟩ =>
    Or.inr ⟨h1.trans h2, listLexGt_trans h1s h2s⟩

lemma listLexGt_asymm {α : Type*} [Preorder α] {l₁ l₂ : List α}
    (h1 : listLexGt l₁ l₂) (h2 : listLexGt l₂ l₁) : False :=
  listLexGt_irrefl l₁ (listLexGt_trans h1 h2)

lemma listLexGt_trichotomous {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      listLexGt l₁ l₂ ∨ l₁ = l₂ ∨ listLexGt l₂ l₁
  | [], [], _ => Or.inr (Or.inl rfl)
  | x :: xs, y :: ys, hlen => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    rcases lt_trichotomy y x with hxy | hxy | hxy
    · exact Or.inl (Or.inl hxy)
    · rcases listLexGt_trichotomous hlen' with h | h | h
      · exact Or.inl (Or.inr ⟨hxy.symm, h⟩)
      · exact Or.inr (Or.inl (by rw [hxy, h]))
      · exact Or.inr (Or.inr (Or.inr ⟨hxy, h⟩))
    · exact Or.inr (Or.inr (Or.inl hxy))

section PBWInvariants

variable {R : Type*}

/-- Degree-$r$ length $\mathrm{lth}_r(u)$ of a PBW exponent vector $\alpha$. -/
@[expose] noncomputable def lthAt (α : PBWMode R →₀ ℕ) (r : R) : ℕ :=
  α.sum fun p n ↦ @ite _ (p.deg = r) (Classical.propDecidable _) n 0

/-- Total length $\mathrm{lth}(u)$ of a PBW exponent vector $\alpha$. -/
@[expose] noncomputable def lth (α : PBWMode R →₀ ℕ) : ℕ :=
  α.degree

/-- Degree sequence $\mathcal{D}(u)$ in non-increasing order. -/
@[expose] noncomputable def degSeq [LinearOrder R] (α : PBWMode R →₀ ℕ) : List R :=
  (α.toMultiset.sort (· ≤ ·)).map PBWMode.deg

/-- Mode sequence $\mathcal{T}(u)$ aligned with $\mathcal{D}(u)$. -/
@[expose] noncomputable def modeSeq [LinearOrder R] (α : PBWMode R →₀ ℕ) : List ℤ :=
  (α.toMultiset.sort (· ≤ ·)).map PBWMode.mode

/-- Support set $\mathcal{D}_{\mathrm{set}}(u)$ of degrees appearing in $\alpha$. -/
@[expose] noncomputable def degSet (α : PBWMode R →₀ ℕ) : Finset R :=
  @Finset.image _ _ (Classical.decEq R) PBWMode.deg α.support

/-- Support set $\mathcal{T}_{r,\mathrm{set}}(u)$ of modes at degree $r$ in $\alpha$. -/
@[expose] noncomputable def modeSetAt (α : PBWMode R →₀ ℕ) (r : R) : Finset ℤ :=
  Finset.image PBWMode.mode
    (@Finset.filter _ (fun p : PBWMode R ↦ p.deg = r) (fun _ ↦ Classical.propDecidable _) α.support)

/-- Total mode support set $\mathcal{T}_{\mathrm{set}}(u)$ of $\alpha$. -/
@[expose] noncomputable def modeSet (α : PBWMode R →₀ ℕ) : Finset ℤ :=
  Finset.image PBWMode.mode α.support

/-- Principal strict lexicographic total order $\alpha \succ \beta$ on PBW exponent vectors. -/
@[expose] noncomputable def pbwGt [LinearOrder R] (α β : PBWMode R →₀ ℕ) : Prop :=
  lth β < lth α ∨
    (lth α = lth β ∧ listLexGt (degSeq α) (degSeq β)) ∨
    (lth α = lth β ∧ degSeq α = degSeq β ∧ listLexGt (modeSeq α) (modeSeq β))

lemma lthAt_def (α : PBWMode R →₀ ℕ) (r : R) :
    lthAt α r = α.sum fun p n ↦ @ite _ (p.deg = r) (Classical.propDecidable _) n 0 := rfl

lemma lth_def (α : PBWMode R →₀ ℕ) : lth α = α.degree := rfl

lemma modeSetAt_def (α : PBWMode R →₀ ℕ) (r : R) :
    modeSetAt α r = Finset.image PBWMode.mode
      (@Finset.filter _ (fun p : PBWMode R ↦ p.deg = r)
        (fun _ ↦ Classical.propDecidable _) α.support) := rfl

lemma degSeq_def [LinearOrder R] (α : PBWMode R →₀ ℕ) :
    degSeq α = (α.toMultiset.sort (· ≤ ·)).map PBWMode.deg := rfl

lemma modeSeq_def [LinearOrder R] (α : PBWMode R →₀ ℕ) :
    modeSeq α = (α.toMultiset.sort (· ≤ ·)).map PBWMode.mode := rfl

lemma degSet_def (α : PBWMode R →₀ ℕ) :
    degSet α = @Finset.image _ _ (Classical.decEq R) PBWMode.deg α.support := rfl

lemma modeSet_def (α : PBWMode R →₀ ℕ) :
    modeSet α = Finset.image PBWMode.mode α.support := rfl

@[simp]
lemma lth_zero : lth (0 : PBWMode R →₀ ℕ) = 0 := by
  simp [lth]

@[simp]
lemma lth_single (p : PBWMode R) (n : ℕ) : lth (Finsupp.single p n) = n := by
  simp [lth, Finsupp.degree_single]

@[simp]
lemma lth_add (α β : PBWMode R →₀ ℕ) : lth (α + β) = lth α + lth β := by
  simp [lth]

@[simp]
lemma lthAt_zero (r : R) : lthAt (0 : PBWMode R →₀ ℕ) r = 0 := by
  classical
  simp [lthAt]

lemma lthAt_add (α β : PBWMode R →₀ ℕ) (r : R) :
    lthAt (α + β) r = lthAt α r + lthAt β r := by
  classical
  simp only [lthAt]
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p n₁ n₂; split_ifs <;> simp

@[simp]
lemma lthAt_single [DecidableEq R] (p : PBWMode R) (n : ℕ) (r : R) :
    lthAt (Finsupp.single p n) r = if p.deg = r then n else 0 := by
  classical
  by_cases h : p.deg = r
  · simp [lthAt, h]
  · simp [lthAt, h]

lemma length_degSeq [LinearOrder R] (α : PBWMode R →₀ ℕ) :
    (degSeq α).length = lth α := by
  rw [degSeq, List.length_map, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth]

lemma length_modeSeq [LinearOrder R] (α : PBWMode R →₀ ℕ) :
    (modeSeq α).length = lth α := by
  rw [modeSeq, List.length_map, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth]

lemma mem_degSet_iff {α : PBWMode R →₀ ℕ} {r : R} :
    r ∈ degSet α ↔ ∃ k : ℤ, ⟨r, k⟩ ∈ α.support := by
  classical
  simp only [degSet, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.mode, hp⟩
  · rintro ⟨k, hk⟩; exact ⟨⟨r, k⟩, hk, rfl⟩

lemma mem_modeSet_iff {α : PBWMode R →₀ ℕ} {k : ℤ} :
    k ∈ modeSet α ↔ ∃ r : R, ⟨r, k⟩ ∈ α.support := by
  classical
  simp only [modeSet, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.deg, hp⟩
  · rintro ⟨r, hk⟩; exact ⟨⟨r, k⟩, hk, rfl⟩

lemma lthAt_pos_iff_mem_degSet {α : PBWMode R →₀ ℕ} {r : R} :
    0 < lthAt α r ↔ r ∈ degSet α := by
  classical
  simp only [lthAt, Finsupp.sum, Finset.sum_pos_iff, Finsupp.mem_support_iff, ne_eq,
    mem_degSet_iff]
  constructor
  · rintro ⟨p, hp, hpos⟩
    split_ifs at hpos with hdeg
    · cases p; dsimp at hdeg; subst hdeg; exact ⟨_, hp⟩
    · omega
  · rintro ⟨k, hk⟩
    refine ⟨⟨r, k⟩, hk, ?_⟩
    simp only [↓reduceIte]
    exact Nat.pos_of_ne_zero hk

/-- `pbwGt` is irreflexive. -/
theorem pbwGt_irrefl [LinearOrder R] (α : PBWMode R →₀ ℕ) : ¬ pbwGt α α := by
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
  · exact lt_irrefl _ h
  · exact listLexGt_irrefl _ h
  · exact listLexGt_irrefl _ h

/-- `pbwGt` is asymmetric. -/
theorem pbwGt_asymm [LinearOrder R] {α β : PBWMode R →₀ ℕ} (h : pbwGt α β) :
    ¬ pbwGt β α := by
  rintro h'
  rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with h1' | ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
  · exact lt_asymm h1 h1'
  · omega
  · omega
  · omega
  · exact listLexGt_asymm h2 h2'
  · rw [h2'] at h2; exact listLexGt_irrefl _ h2
  · omega
  · rw [h2] at h2'; exact listLexGt_irrefl _ h2'
  · exact listLexGt_asymm h3 h3'

/-- `pbwGt` is transitive. -/
theorem pbwGt_trans [LinearOrder R] {α β γ : PBWMode R →₀ ℕ}
    (h1 : pbwGt α β) (h2 : pbwGt β γ) : pbwGt α γ := by
  rcases h1 with h1 | ⟨h1, h1d⟩ | ⟨h1, h1d, h1m⟩ <;>
    rcases h2 with h2 | ⟨h2, h2d⟩ | ⟨h2, h2d, h2m⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr (Or.inl ⟨h1.trans h2, listLexGt_trans h1d h2d⟩)
  · exact Or.inr (Or.inl ⟨h1.trans h2, h2d ▸ h1d⟩)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr (Or.inl ⟨h1.trans h2, h1d ▸ h2d⟩)
  · exact Or.inr (Or.inr ⟨h1.trans h2, h1d.trans h2d, listLexGt_trans h1m h2m⟩)

private lemma eq_of_degSeq_modeSeq_eq [LinearOrder R] {α β : PBWMode R →₀ ℕ}
    (hd : degSeq α = degSeq β) (hm : modeSeq α = modeSeq β) : α = β := by
  have hsort : α.toMultiset.sort (· ≤ ·) = β.toMultiset.sort (· ≤ ·) := by
    apply List.ext_getElem
    · have h1 := congrArg List.length hd
      simpa [degSeq] using h1
    · intro i hi1 hi2
      ext
      · have h1 := congrArg (fun l : List R ↦ l[i]?) hd
        simp only [degSeq, List.getElem?_map] at h1
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
        exact Option.some.inj h1
      · have h2 := congrArg (fun l : List ℤ ↦ l[i]?) hm
        simp only [modeSeq, List.getElem?_map] at h2
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h2
        exact Option.some.inj h2
  have hms : α.toMultiset = β.toMultiset := by
    rw [← Multiset.sort_eq α.toMultiset (· ≤ ·), hsort,
      Multiset.sort_eq β.toMultiset (· ≤ ·)]
  ext p
  rw [← Finsupp.count_toMultiset, hms, Finsupp.count_toMultiset]

/-- `pbwGt` is trichotomous: distinct exponent vectors are strictly comparable. -/
theorem pbwGt_trichotomous [LinearOrder R] (α β : PBWMode R →₀ ℕ) :
    pbwGt α β ∨ α = β ∨ pbwGt β α := by
  rcases lt_trichotomy (lth β) (lth α) with hl | hl | hl
  · exact Or.inl (Or.inl hl)
  · have hlenD : (degSeq α).length = (degSeq β).length := by
      rw [length_degSeq, length_degSeq, hl]
    rcases listLexGt_trichotomous hlenD with hd | hd | hd
    · exact Or.inl (Or.inr (Or.inl ⟨hl.symm, hd⟩))
    · have hlenM : (modeSeq α).length = (modeSeq β).length := by
        rw [length_modeSeq, length_modeSeq, hl]
      rcases listLexGt_trichotomous hlenM with hm | hm | hm
      · exact Or.inl (Or.inr (Or.inr ⟨hl.symm, hd, hm⟩))
      · exact Or.inr (Or.inl (eq_of_degSeq_modeSeq_eq hd hm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, hd.symm, hm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hd⟩)))
  · exact Or.inr (Or.inr (Or.inl hl))

end PBWInvariants

end Papers.arxiv_2509_24574
