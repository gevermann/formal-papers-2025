module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import Papers.arxiv_2511_18156.KKInv
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# Algebraic Bridges Between NSym and Sym Kostka Matrices

Formalizes the algebraic and noncommutative symmetric-function bridge results of
`arXiv:2511.18156v1` (Section 1, Section 2, and Section 3) under standard Lean axioms:

1. **Tunnel hook covering formula for $\tilde{K}^{-1}$ (`thm:thcinvkostka`)**: `thcSignedCard α β`
   equals `NSym.coeffH α (NSym.immaculateComp (R := ℤ) β)`, yielding the expansion of
   `NSym.immaculateComp (R := ℤ) β` in `NSym.HBasis` via `thcSignedCard`.
2. **Immaculate tableau formula for $\tilde{K}$ (`thm:itnsmykostka`) and algebraic `Th:One` /
   `Th:Two`**: combining `sum_compsOfWeight_itCard_mul_thcSignedCard` with
   `NSym.det_immaculateTransitionMatrix` identifies `itMatrix n` with
   `((NSym.immaculateTransitionMatrix ℤ n)⁻¹)ᵀ`, proves `HBasis_eq_sum_itCard_smul_immaculateComp`,
   and yields `itMatrix n * nsymKostkaInvMatrix n = 1` and
   `nsymKostkaInvMatrix n * itMatrix n = 1`.
3. **Tunnel hook formula for $K^{-1}$ (`eq:kostka-in-terms-thc`)**: applying
   `NSym.forgetToMvPoly (Fin n)` to the immaculate expansion of `partitionToComp μ` yields
   `kostkaMatrix n * thcSymInvMatrix n = 1`, hence `(kostkaMatrix n)⁻¹ = thcSymInvMatrix n` and
   two-sided invertibility of `kostkaMatrix n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18156

open Finset
open scoped Matrix

/-! ### Signed Tunnel Hook Count and `thm:thcinvkostka` -/

section THCKostka

/-- The signed count $\sum_{T \in \mathrm{THC}_{\alpha,\beta}} \mathrm{sgn}(T)$ of tunnel hook
coverings of content `α` and shape `β`. -/
noncomputable def thcSignedCard (α β : List ℕ+) : ℤ :=
  ∑ T ∈ thcSet α β, (T.sgn : ℤ)

/-- Definitional expansion of `thcSignedCard`. -/
theorem thcSignedCard_def (α β : List ℕ+) :
    thcSignedCard α β = ∑ T ∈ thcSet α β, (T.sgn : ℤ) := rfl

/-- **Tunnel hook covering interpretation of the inverse NSym Kostka matrix**
(`thm:thcinvkostka`): for all strong compositions `α` and `β`, the signed count of tunnel hook
coverings of content `α` and shape `β` equals the `HBasis α` coefficient of
`NSym.immaculateComp (R := ℤ) β`. -/
theorem thcSignedCard_eq_coeffH_immaculateComp (α β : List ℕ+) :
    thcSignedCard α β = NSym.coeffH α (NSym.immaculateComp (R := ℤ) β) := by
  have hterm (σ : Equiv.Perm (Fin β.length)) :
      NSym.coeffH α (Equiv.Perm.sign σ • (List.ofFn fun i : Fin β.length ↦
        (NSym.immaculateMatrix (R := ℤ) fun r ↦ ((β.get r : ℕ+) : ℤ)) i (σ i)).prod) =
      (Equiv.Perm.sign σ : ℤ) *
        if (∀ i : Fin β.length, 0 ≤ (β[i].val : ℤ) + (σ i : ℕ) - (i : ℕ)) ∧
            NSym.flattenIntSeq (fun i : Fin β.length ↦
              (β[i].val : ℤ) + (σ i : ℕ) - (i : ℕ)) = α then 1 else 0 := by
    rw [Units.smul_def, map_zsmul, smul_eq_mul]
    congr 1
    have hseq : (List.ofFn fun i : Fin β.length ↦
        (NSym.immaculateMatrix (R := ℤ) fun r ↦ ((β.get r : ℕ+) : ℤ)) i (σ i)).prod =
        NSym.HSeq (R := ℤ)
          (fun i : Fin β.length ↦ (β[i].val : ℤ) + (σ i : ℕ) - (i : ℕ)) := by
      rw [NSym.HSeq_def, NSym.HList_def, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      rw [NSym.immaculateMatrix_apply]
      exact congrArg (NSym.HGen (R := ℤ))
        (by simp only [List.get_eq_getElem, Fin.getElem_fin]; omega)
    rw [hseq, NSym.coeffH_HSeq]
  rw [NSym.immaculateComp_eq_ncDet, Matrix.ncDet_def, map_sum]
  simp_rw [hterm]
  have hfilt : thcSet α β = Finset.univ.filter
      fun T : THC β ↦ (∀ i : Fin β.length, 0 ≤ T.delta i) ∧ T.content = α := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_thcSet_iff]
  rw [thcSignedCard_def, hfilt, Finset.sum_filter,
    ← Equiv.sum_comp (thcEquivPerm (fun i : Fin β.length ↦ (β[i].val : ℤ))).symm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsgn : ((thcEquivPerm (fun i : Fin β.length ↦ (β[i].val : ℤ))).symm σ).sgn =
      Equiv.Perm.sign σ := by
    rw [TunnelHookCovering.sgn_eq, thcEquivPerm_symm_apply, perm_permToTHC]
  have hdelta : ((thcEquivPerm (fun i : Fin β.length ↦ (β[i].val : ℤ))).symm σ).delta =
      fun i : Fin β.length ↦ (β[i].val : ℤ) + (σ i : ℕ) - (i : ℕ) := by
    ext i
    rw [TunnelHookCovering.delta_eq, thcEquivPerm_symm_apply, perm_permToTHC]
  have hcont : ((thcEquivPerm (fun i : Fin β.length ↦ (β[i].val : ℤ))).symm σ).content =
      NSym.flattenIntSeq (fun i : Fin β.length ↦ (β[i].val : ℤ) + (σ i : ℕ) - (i : ℕ)) := by
    rw [TunnelHookCovering.content_def, hdelta]
  rw [hsgn, hdelta, hcont, mul_ite, mul_one, mul_zero]

/-- Weight-homogeneity of the signed tunnel hook count: `thcSignedCard α β = 0` when
`NSym.compWeight α ≠ NSym.compWeight β`. -/
theorem thcSignedCard_eq_zero_of_weight_ne {α β : List ℕ+}
    (hne : NSym.compWeight α ≠ NSym.compWeight β) : thcSignedCard α β = 0 := by
  rw [thcSignedCard_eq_coeffH_immaculateComp, NSym.coeffH_immaculateComp_eq_zero_of_weight_ne hne]

/-- Diagonal unit value of the signed tunnel hook count: `thcSignedCard α α = 1`. -/
@[simp] theorem thcSignedCard_self (α : List ℕ+) : thcSignedCard α α = 1 := by
  rw [thcSignedCard_eq_coeffH_immaculateComp, NSym.coeffH_immaculateComp_self]

/-- Expansion of the immaculate function $\mathfrak{S}_\beta$ over $\mathbb{Z}$ in the complete
homogeneous basis with coefficients given by signed tunnel hook covering counts. -/
theorem immaculateComp_eq_sum_thcSignedCard (β : List ℕ+) :
    (NSym.immaculateComp β : NSym ℤ) =
      ∑ α ∈ NSym.compsOfWeight (NSym.compWeight β), thcSignedCard α β • NSym.HBasis α := by
  rw [NSym.immaculateComp_eq_sum_compsOfWeight_HBasis]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [thcSignedCard_eq_coeffH_immaculateComp]

end THCKostka

/-! ### Immaculate Kostka Matrix, `thm:itnsmykostka`, and Algebraic `Th:One` / `Th:Two` -/

section NSymKostkaMatrix

/-- The weight-$n$ inverse immaculate Kostka matrix $\tilde{K}^{-1}_{\alpha,\beta} =
\sum_{T \in \mathrm{THC}_{\alpha,\beta}} \mathrm{sgn}(T)$ indexed by strong compositions of
weight $n$. -/
noncomputable def nsymKostkaInvMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ NSym.compsOfWeight n}
      {α : List ℕ+ // α ∈ NSym.compsOfWeight n} ℤ :=
  Matrix.of fun α β ↦ thcSignedCard α.1 β.1

theorem nsymKostkaInvMatrix_apply (n : ℕ) (α β : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n}) :
    nsymKostkaInvMatrix n α β = thcSignedCard α.1 β.1 := rfl

/-- The combinatorial weight-$n$ immaculate Kostka matrix
$\tilde{K}_{\alpha,\beta} = |\mathrm{IT}_{\alpha,\beta}|$ indexed by strong compositions of
weight $n$. -/
noncomputable def itMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ NSym.compsOfWeight n}
      {α : List ℕ+ // α ∈ NSym.compsOfWeight n} ℤ :=
  Matrix.of fun α β ↦ (itCard α.1 β.1 : ℤ)

theorem itMatrix_apply (n : ℕ) (α β : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n}) :
    itMatrix n α β = (itCard α.1 β.1 : ℤ) := rfl

/-- By `thm:thcinvkostka`, `nsymKostkaInvMatrix n` is the transpose of
`NSym.immaculateTransitionMatrix ℤ n`. -/
theorem nsymKostkaInvMatrix_eq_transpose (n : ℕ) :
    nsymKostkaInvMatrix n = (NSym.immaculateTransitionMatrix ℤ n)ᵀ := by
  ext α β
  rw [nsymKostkaInvMatrix_apply, Matrix.transpose_apply,
    NSym.immaculateTransitionMatrix_apply, thcSignedCard_eq_coeffH_immaculateComp]

/-- The inverse immaculate Kostka matrix has determinant `1`. -/
@[simp] theorem det_nsymKostkaInvMatrix (n : ℕ) : (nsymKostkaInvMatrix n).det = 1 := by
  rw [nsymKostkaInvMatrix_eq_transpose, Matrix.det_transpose, NSym.det_immaculateTransitionMatrix]

/-- The inverse immaculate Kostka matrix is invertible over `ℤ`. -/
theorem isUnit_det_nsymKostkaInvMatrix (n : ℕ) : IsUnit (nsymKostkaInvMatrix n).det := by
  rw [det_nsymKostkaInvMatrix]; exact isUnit_one

/-- **Algebraic `Th:One` ($\tilde{K} \tilde{K}^{-1} = I$)**: matrix formulation of
`sum_compsOfWeight_itCard_mul_thcSignedCard`. -/
theorem itMatrix_mul_nsymKostkaInvMatrix (n : ℕ) : itMatrix n * nsymKostkaInvMatrix n = 1 := by
  ext α β
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ γ : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n},
        itMatrix n α γ * nsymKostkaInvMatrix n γ β =
      ∑ γ ∈ NSym.compsOfWeight n,
        (itCard α.1 γ : ℤ) * ∑ T ∈ thcSet γ β.1, (T.sgn : ℤ) := by
    rw [← Finset.sum_attach (NSym.compsOfWeight n)
      (fun γ ↦ (itCard α.1 γ : ℤ) * ∑ T ∈ thcSet γ β.1, (T.sgn : ℤ))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [itMatrix_apply, nsymKostkaInvMatrix_apply, thcSignedCard_def]
  rw [hsum, sum_compsOfWeight_itCard_mul_thcSignedCard (NSym.mem_compsOfWeight_iff.mp α.2)]
  exact if_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ rfl rfl

/-- The combinatorial immaculate Kostka matrix `itMatrix n` equals the transpose inverse of
`NSym.immaculateTransitionMatrix ℤ n`. -/
theorem itCard_eq_inv_immaculateTransitionMatrix (n : ℕ) :
    itMatrix n = ((NSym.immaculateTransitionMatrix ℤ n)⁻¹)ᵀ := by
  have hinv : (nsymKostkaInvMatrix n)⁻¹ = itMatrix n :=
    Matrix.inv_eq_left_inv (itMatrix_mul_nsymKostkaInvMatrix n)
  rw [← hinv, nsymKostkaInvMatrix_eq_transpose, Matrix.transpose_nonsing_inv]

/-- Entrywise identification of `itCard α.1 β.1` with the corresponding entry of
`(NSym.immaculateTransitionMatrix ℤ n)⁻¹`. -/
theorem itCard_eq_inv_immaculateTransitionMatrix_apply {n : ℕ}
    (α β : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n}) :
    (itCard α.1 β.1 : ℤ) = (NSym.immaculateTransitionMatrix ℤ n)⁻¹ β α := by
  have h := congrArg (fun M ↦ M α β) (itCard_eq_inv_immaculateTransitionMatrix n)
  simpa only [itMatrix_apply, Matrix.transpose_apply] using h

/-- **Immaculate tableau interpretation of the NSym Kostka matrix** (`thm:itnsmykostka`):
for every strong composition `β`,
$H_\beta = \sum_{\alpha \vDash |\beta|} |\mathrm{IT}_{\alpha,\beta}|\,\mathfrak{S}_\alpha$. -/
theorem HBasis_eq_sum_itCard_smul_immaculateComp (β : List ℕ+) :
    (NSym.HBasis β : NSym ℤ) =
      ∑ α ∈ NSym.compsOfWeight (NSym.compWeight β),
        (itCard α β : ℤ) • NSym.immaculateComp α := by
  let n := NSym.compWeight β
  let β' : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n} := ⟨β, NSym.mem_compsOfWeight_iff.mpr rfl⟩
  rw [NSym.HBasis_eq_sum_compsOfWeight_immaculateComp,
    ← Finset.sum_attach (NSym.compsOfWeight n)
      (fun α ↦ (itCard α β : ℤ) • (NSym.immaculateComp α : NSym ℤ))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [itCard_eq_inv_immaculateTransitionMatrix_apply α β']

/-- **Algebraic `Th:Two` ($\tilde{K}^{-1} \tilde{K} = I$)**: deduced algebraically from
`itMatrix_mul_nsymKostkaInvMatrix` via matrix inverse commutativity. -/
theorem nsymKostkaInvMatrix_mul_itMatrix (n : ℕ) : nsymKostkaInvMatrix n * itMatrix n = 1 := by
  rw [← Matrix.inv_eq_left_inv (itMatrix_mul_nsymKostkaInvMatrix n)]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_nsymKostkaInvMatrix n)

/-- **Algebraic `Th:Two` in sum form**:
$\sum_{\gamma \vDash n} \tilde{K}^{-1}_{\beta,\gamma} |\mathrm{IT}_{\gamma,\alpha}| =
\delta_{\beta,\alpha}$ for strong compositions $\alpha, \beta \vDash n$. -/
theorem sum_compsOfWeight_thcSignedCard_mul_itCard {n : ℕ} {α β : List ℕ+}
    (hα : NSym.compWeight α = n) (hβ : NSym.compWeight β = n) :
    ∑ γ ∈ NSym.compsOfWeight n, thcSignedCard β γ * (itCard γ α : ℤ) =
      if β = α then 1 else 0 := by
  let α' : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n} := ⟨α, NSym.mem_compsOfWeight_iff.mpr hα⟩
  let β' : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n} := ⟨β, NSym.mem_compsOfWeight_iff.mpr hβ⟩
  have h := congrArg (fun M ↦ M β' α') (nsymKostkaInvMatrix_mul_itMatrix n)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp_rw [nsymKostkaInvMatrix_apply, itMatrix_apply] at h
  rw [← Finset.sum_attach (NSym.compsOfWeight n)
    (fun γ ↦ thcSignedCard β γ * (itCard γ α : ℤ))]
  exact h.trans (if_congr ⟨fun he ↦ congrArg Subtype.val he, fun he ↦ Subtype.ext he⟩ rfl rfl)

/-- The combinatorial immaculate Kostka matrix `itMatrix n` has determinant `1`. -/
@[simp] theorem det_itMatrix (n : ℕ) : (itMatrix n).det = 1 := by
  have h := congrArg Matrix.det (itMatrix_mul_nsymKostkaInvMatrix n)
  rw [Matrix.det_mul, det_nsymKostkaInvMatrix, mul_one, Matrix.det_one] at h; exact h

end NSymKostkaMatrix

/-! ### Classical Kostka Matrix and `eq:kostka-in-terms-thc` -/

section ClassicalKostka

/-- The classical Kostka matrix $K_{\lambda,\mu}$ on partitions of $n$, with entry
`TauCeti.kostkaNumber lam mu` counting semistandard Young tableaux of shape `lam` and content
`mu`. -/
noncomputable def kostkaMatrix (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  Matrix.of fun lam mu ↦ (TauCeti.kostkaNumber lam mu : ℤ)

theorem kostkaMatrix_apply (n : ℕ) (lam mu : n.Partition) :
    kostkaMatrix n lam mu = (TauCeti.kostkaNumber lam mu : ℤ) := rfl

/-- The signed tunnel hook covering formula candidate for the classical inverse Kostka matrix
(`eq:kostka-in-terms-thc`):
$\sum_{\alpha \vDash n,\, \mathrm{dec}(\alpha) = \lambda}
\sum_{T \in \mathrm{THC}_{\alpha,\mu}} \mathrm{sgn}(T)$. -/
noncomputable def thcSymInvMatrix (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  Matrix.of fun lam mu ↦
    ∑ α ∈ (NSym.compsOfWeight n).filter (fun α ↦ (decComp α).parts = lam.parts),
      thcSignedCard α (partitionToComp mu)

theorem thcSymInvMatrix_apply (n : ℕ) (lam mu : n.Partition) :
    thcSymInvMatrix n lam mu =
      ∑ α ∈ (NSym.compsOfWeight n).filter (fun α ↦ (decComp α).parts = lam.parts),
        thcSignedCard α (partitionToComp mu) := rfl

/-- Part-equality `(decComp α).parts = lam.parts` is equivalent to `dec(α) = lam` after casting
`decComp α` along `NSym.compWeight α = n`. -/
theorem decComp_cast_eq_iff {n : ℕ} {α : List ℕ+} (hα : NSym.compWeight α = n)
    (lam : n.Partition) :
    Equiv.cast (congrArg Nat.Partition hα) (decComp α) = lam ↔ (decComp α).parts = lam.parts := by
  rw [Nat.Partition.ext_iff, TauCeti.parts_equivCast hα]

private lemma forgetToMvPoly_immaculateComp_partitionToComp {n : ℕ} (mu : n.Partition) :
    NSym.forgetToMvPoly (R := ℤ) (Fin n) (NSym.immaculateComp (partitionToComp mu)) =
      TauCeti.schurPoly (Fin n) ℤ mu := by
  have himm : (NSym.immaculateComp (partitionToComp mu) : NSym ℤ) =
      NSym.immaculate fun i : Fin (partitionToComp mu).length ↦
        ((YoungDiagram.ofPartition mu).rowLen i : ℤ) := by
    rw [NSym.immaculateComp_def, NSym.immaculate_def]
    refine congrArg NSym.immaculateList (List.ext_getElem (by simp) fun i hi _ ↦ ?_)
    have hi' : i < (partitionToComp mu).length := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    exact congrArg Nat.cast (partitionToComp_getElem_eq_rowLen mu i hi')
  have hcol : (YoungDiagram.ofPartition mu).colLen 0 ≤ (partitionToComp mu).length := by
    rw [YoungDiagram.colLen_zero_ofPartition, length_partitionToComp]
  rw [himm, NSym.forgetToMvPoly_immaculate_eq_diagramSchurPoly n _ hcol,
    TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

private lemma forgetToMvPoly_HBasis_eq_hsymmPart {n : ℕ} {α : List ℕ+} {lam : n.Partition}
    (h : (decComp α).parts = lam.parts) :
    NSym.forgetToMvPoly (R := ℤ) (Fin n) (NSym.HBasis α) =
      MvPolynomial.hsymmPart (Fin n) ℤ lam := by
  rw [NSym.forgetToMvPoly_HBasis, MvPolynomial.hsymmPart, ← h, decComp_parts,
    Multiset.map_coe, Multiset.prod_coe, List.map_map]; rfl

/-- **Classical Kostka matrix right-inverse identity** (`kostkaMatrix n * thcSymInvMatrix n = 1`):
deduced by projecting `immaculateComp_eq_sum_thcSignedCard (partitionToComp μ)` via
`NSym.forgetToMvPoly (Fin n)` and using `TauCeti.linearIndependent_schurPoly`. -/
theorem kostkaMatrix_mul_thcSymInvMatrix (n : ℕ) : kostkaMatrix n * thcSymInvMatrix n = 1 := by
  ext lam mu
  have h1 : TauCeti.schurPoly (Fin n) ℤ mu =
      ∑ α ∈ NSym.compsOfWeight n,
        thcSignedCard α (partitionToComp mu) •
          NSym.forgetToMvPoly (R := ℤ) (Fin n) (NSym.HBasis α) := by
    have hcomp := congrArg (NSym.forgetToMvPoly (R := ℤ) (Fin n))
      (immaculateComp_eq_sum_thcSignedCard (partitionToComp mu))
    rw [forgetToMvPoly_immaculateComp_partitionToComp, compWeight_partitionToComp,
      map_sum] at hcomp
    simpa only [map_smul] using hcomp
  have h2 :
      ∑ α ∈ NSym.compsOfWeight n,
        thcSignedCard α (partitionToComp mu) •
          NSym.forgetToMvPoly (R := ℤ) (Fin n) (NSym.HBasis α) =
      ∑ nu : n.Partition,
        thcSymInvMatrix n nu mu • MvPolynomial.hsymmPart (Fin n) ℤ nu := by
    let f (α : List ℕ+) :=
      thcSignedCard α (partitionToComp mu) • NSym.forgetToMvPoly (R := ℤ) (Fin n) (NSym.HBasis α)
    symm
    calc
      ∑ nu : n.Partition, thcSymInvMatrix n nu mu • MvPolynomial.hsymmPart (Fin n) ℤ nu
          = ∑ nu : n.Partition,
              ∑ α ∈ (NSym.compsOfWeight n).filter (fun α ↦ (decComp α).parts = nu.parts),
                f α := Finset.sum_congr rfl fun nu _ ↦ by
            rw [thcSymInvMatrix_apply, Finset.sum_smul]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            dsimp only [f]; rw [forgetToMvPoly_HBasis_eq_hsymmPart (Finset.mem_filter.mp hα).2]
      _ = ∑ α ∈ NSym.compsOfWeight n,
            ∑ nu : n.Partition, if (decComp α).parts = nu.parts then f α else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ α ∈ NSym.compsOfWeight n, f α := Finset.sum_congr rfl fun α hα ↦ by
          let nu₀ : n.Partition :=
            ⟨(decComp α).parts, (decComp α).parts_pos,
              (decComp α).parts_sum.trans (NSym.mem_compsOfWeight_iff.mp hα)⟩
          rw [Finset.sum_eq_single nu₀ (fun nu _ hne ↦
            ite_eq_right fun heq ↦ hne (Nat.Partition.ext heq.symm))
            (fun hnot ↦ absurd (Finset.mem_univ nu₀) hnot), ite_eq_left rfl]
  have h3 :
      ∑ nu : n.Partition, thcSymInvMatrix n nu mu • MvPolynomial.hsymmPart (Fin n) ℤ nu =
      ∑ rho : n.Partition,
        (kostkaMatrix n * thcSymInvMatrix n) rho mu • TauCeti.schurPoly (Fin n) ℤ rho := by
    simp_rw [TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (Fin n) (R := ℤ),
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rho _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1; exact Finset.sum_congr rfl fun nu _ ↦ by rw [kostkaMatrix_apply, mul_comm]
  have h4 : TauCeti.schurPoly (Fin n) ℤ mu =
      ∑ rho : n.Partition,
        ((1 : Matrix n.Partition n.Partition ℤ) rho mu) • TauCeti.schurPoly (Fin n) ℤ rho := by
    symm; rw [Finset.sum_eq_single mu]
    · simp
    · intro rho _ hne; rw [Matrix.one_apply_ne hne, zero_smul]
    · exact fun hnot ↦ absurd (Finset.mem_univ mu) hnot
  have heq :
      ∑ rho : n.Partition,
        ((kostkaMatrix n * thcSymInvMatrix n) rho mu -
          (1 : Matrix n.Partition n.Partition ℤ) rho mu) •
          TauCeti.schurPoly (Fin n) ℤ rho = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact (h4.symm.trans (h1.trans (h2.trans h3))).symm
  have hli := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_schurPoly (σ := Fin n) (R := ℤ) (by simp))
    (fun rho ↦ (kostkaMatrix n * thcSymInvMatrix n) rho mu -
      (1 : Matrix n.Partition n.Partition ℤ) rho mu) heq lam
  exact sub_eq_zero.mp hli

/-- The classical Kostka matrix `kostkaMatrix n` has unit determinant over `ℤ`. -/
theorem isUnit_det_kostkaMatrix (n : ℕ) : IsUnit (kostkaMatrix n).det :=
  Matrix.isUnit_det_of_right_inverse (kostkaMatrix_mul_thcSymInvMatrix n)

/-- Matrix form of `eq:kostka-in-terms-thc`: `(kostkaMatrix n)⁻¹ = thcSymInvMatrix n`. -/
theorem inv_kostkaMatrix_eq_thcSymInvMatrix (n : ℕ) : (kostkaMatrix n)⁻¹ = thcSymInvMatrix n :=
  Matrix.inv_eq_right_inv (kostkaMatrix_mul_thcSymInvMatrix n)

/-- **Tunnel hook covering formula for the classical inverse Kostka matrix**
(`eq:kostka-in-terms-thc`): for all partitions `lam, mu : n.Partition`,
$K^{-1}_{\lambda,\mu} = \sum_{\alpha \vDash n,\, \mathrm{dec}(\alpha) = \lambda}
\sum_{T \in \mathrm{THC}_{\alpha,\mu}} \mathrm{sgn}(T)$. -/
theorem eq_kostka_inv_in_terms_thc (n : ℕ) (lam mu : n.Partition) :
    (kostkaMatrix n)⁻¹ lam mu =
      ∑ α ∈ (NSym.compsOfWeight n).filter (fun α ↦ (decComp α).parts = lam.parts),
        thcSignedCard α (partitionToComp mu) := by
  rw [inv_kostkaMatrix_eq_thcSymInvMatrix, thcSymInvMatrix_apply]

/-- Right-inverse identity $K K^{-1} = I$ for the classical Kostka matrix. -/
theorem kostkaMatrix_mul_inv_eq_one (n : ℕ) : kostkaMatrix n * (kostkaMatrix n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_kostkaMatrix n)

/-- Left-inverse identity $K^{-1} K = I$ for the classical Kostka matrix. -/
theorem inv_kostkaMatrix_mul_eq_one (n : ℕ) : (kostkaMatrix n)⁻¹ * kostkaMatrix n = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_kostkaMatrix n)

/-- Left-inverse identity for `thcSymInvMatrix`: `thcSymInvMatrix n * kostkaMatrix n = 1`. -/
theorem thcSymInvMatrix_mul_kostkaMatrix (n : ℕ) : thcSymInvMatrix n * kostkaMatrix n = 1 := by
  rw [← inv_kostkaMatrix_eq_thcSymInvMatrix]; exact inv_kostkaMatrix_mul_eq_one n

end ClassicalKostka

/-! ### Concrete Weight-2 Witnesses -/

section Witnesses

private lemma compsOfWeight_two_eq :
    NSym.compsOfWeight 2 = {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
  ext α
  rw [NSym.mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    cases α with
    | nil => simp at hw
    | cons a β =>
      rw [NSym.compWeight_cons] at hw
      cases β with
      | nil => right; congr 1; rw [NSym.compWeight_nil, add_zero] at hw; exact PNat.eq hw
      | cons b γ =>
        rw [NSym.compWeight_cons] at hw
        have ha : 1 ≤ (a : ℕ) := a.pos
        have hb : 1 ≤ (b : ℕ) := b.pos
        have hγ : γ = [] := NSym.compWeight_eq_zero_iff.mp (by omega)
        subst hγ; left
        have ha1 : a = 1 := PNat.eq (show (a : ℕ) = 1 by omega)
        have hb1 : b = 1 := PNat.eq (show (b : ℕ) = 1 by omega)
        rw [ha1, hb1]
  · rintro (rfl | rfl) <;> simp

/-- Concrete weight-2 evaluation of `thcSignedCard`, illustrating `thm:thcinvkostka`. -/
theorem thcSignedCard_two_witness :
    thcSignedCard [(1 : ℕ+), 1] [(1 : ℕ+), 1] = 1 ∧
      thcSignedCard [(2 : ℕ+)] [(1 : ℕ+), 1] = -1 ∧
      thcSignedCard [(1 : ℕ+), 1] [(2 : ℕ+)] = 0 ∧
      thcSignedCard [(2 : ℕ+)] [(2 : ℕ+)] = 1 := by
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  refine ⟨thcSignedCard_self _, ?_, ?_, thcSignedCard_self _⟩
  · rw [thcSignedCard_eq_coeffH_immaculateComp, NSym.immaculateComp_one_one, map_sub,
      NSym.coeffH_HBasis, NSym.coeffH_HBasis, ite_eq_right hne, ite_eq_left rfl, zero_sub]
  · rw [thcSignedCard_eq_coeffH_immaculateComp, NSym.immaculateComp_two,
      NSym.coeffH_HBasis, ite_eq_right hne.symm]

/-- Concrete weight-2 evaluation of `itCard`, illustrating `thm:itnsmykostka`. -/
theorem itCard_two_witness :
    itCard [(1 : ℕ+), 1] [(1 : ℕ+), 1] = 1 ∧
      itCard [(2 : ℕ+)] [(1 : ℕ+), 1] = 1 ∧
      itCard [(1 : ℕ+), 1] [(2 : ℕ+)] = 0 ∧
      itCard [(2 : ℕ+)] [(2 : ℕ+)] = 1 := by
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  have h22 : ([(2 : ℕ+)] : List ℕ+) = [(2 : ℕ+)] := rfl
  have h11 : ([(1 : ℕ+), 1] : List ℕ+) = [(1 : ℕ+), 1] := rfl
  have h1 := congrArg (NSym.coeffH (R := ℤ) [(2 : ℕ+)])
    (HBasis_eq_sum_itCard_smul_immaculateComp [(1 : ℕ+), 1])
  have h2 := congrArg (NSym.coeffH (R := ℤ) [(1 : ℕ+), 1])
    (HBasis_eq_sum_itCard_smul_immaculateComp [(2 : ℕ+)])
  rw [show NSym.compWeight [(1 : ℕ+), 1] = 2 from by decide, compsOfWeight_two_eq,
    Finset.sum_pair hne, map_add, map_smul, map_smul, NSym.immaculateComp_one_one,
    NSym.immaculateComp_two, map_sub, NSym.coeffH_HBasis, NSym.coeffH_HBasis,
    ite_eq_right hne, ite_eq_left h22, itCard_self] at h1
  rw [show NSym.compWeight [(2 : ℕ+)] = 2 from by decide, compsOfWeight_two_eq,
    Finset.sum_pair hne, map_add, map_smul, map_smul, NSym.immaculateComp_one_one,
    NSym.immaculateComp_two, map_sub, NSym.coeffH_HBasis, NSym.coeffH_HBasis,
    ite_eq_right hne.symm, ite_eq_left h11, itCard_self] at h2
  simp only [smul_eq_mul] at h1 h2
  refine ⟨itCard_self _, by omega, by omega, itCard_self _⟩

/-- Concrete weight-2 evaluation of `eq:kostka-in-terms-thc`:
$(K^{(2)})^{-1}_{(2),(1,1)} = -1$. -/
theorem kostkaInv_two_witness :
    (kostkaMatrix 2)⁻¹ (Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 2) = -1 := by
  have hp : partitionToComp (TauCeti.Nat.Partition.ones 2) = [(1 : ℕ+), 1] := by
    refine List.map_injective_iff.mpr (fun _ _ h ↦ PNat.eq h) ?_
    rw [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate, Multiset.coe_sort]
    have hm := List.mergeSort_perm (List.replicate 2 1) (fun x1 x2 ↦ decide (x1 ≥ x2))
    exact (List.eq_replicate_iff (n := 2) (a := 1)).mpr
      ⟨hm.length_eq.trans (by simp), fun x hx ↦ by simpa using hm.mem_iff.mp hx⟩
  have hfilt :
      (NSym.compsOfWeight 2).filter
        (fun α ↦ (decComp α).parts = (Nat.Partition.indiscrete 2).parts) = {[(2 : ℕ+)]} := by
    rw [compsOfWeight_two_eq, Finset.filter_insert, Finset.filter_singleton]
    have h1 : (decComp [(1 : ℕ+), 1]).parts ≠ (Nat.Partition.indiscrete 2).parts := by
      rw [decComp_parts, Nat.Partition.indiscrete_parts (by decide)]; decide
    have h2 : (decComp [(2 : ℕ+)]).parts = (Nat.Partition.indiscrete 2).parts := by
      rw [decComp_parts, Nat.Partition.indiscrete_parts (by decide)]; decide
    rw [ite_eq_right h1, ite_eq_left h2]
  rw [eq_kostka_inv_in_terms_thc, hfilt, Finset.sum_singleton, hp]
  exact thcSignedCard_two_witness.2.1

end Witnesses

end Papers.arxiv_2511_18156
