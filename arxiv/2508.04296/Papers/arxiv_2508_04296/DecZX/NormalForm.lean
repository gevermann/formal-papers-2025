module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.EchelonParam

/-!
# Normal Form, Universality, and Completeness of the Decohered ZX-Calculus

This module completes the main results of Carette, Cojocaru, and Vilmart, *The decohered
ZX-calculus* (`arXiv:2508.04296`):

- Parameter extraction from arbitrary decohered ZX-diagrams into positive green states followed by
  an affine diagram (`extract_params`).
- Canonical normal form `NormalForm n` for `n`-qubit states (including the zero state with empty
  support, and nonzero states in column-reduced echelon form with canonical non-pivot shift and
  positive Fourier normal form).
- Proposition 14 (`prop_diagtonf`, `main.tex:451-453`): every state diagram `D : DecZX 0 n` reduces
  diagrammatically to a `NormalForm n`.
- Proposition 16 (`prop_uniquenf`, `main.tex:465-467`): every affinely supported vector
  `v : 𝔽₂ⁿ → ℝ≥0` has a unique normal form representation.
- Theorem 1 (`thm_decohered_zx`, `decZX_interp_hasAffineSupport`, `decZX_universal`,
  `decZX_complete`, `main.tex:471-473`): the decohered ZX-calculus is sound, universal, and
  complete for nonnegative matrices of affine support.
- Non-representability of the classical AND gate (`andGate_not_representable`, `main.tex:455-457`).
- Non-degenerate joint non-vacuity witness on `𝔽₂²` (`normalForm_nondegenerate_witness`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped NNReal Matrix

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Canonical normal form for `n`-qubit states -/

/-- Canonical normal form for an `n`-qubit decohered ZX state (`main.tex:445-448, 465-467`):
either the zero state (empty affine support) or `fnf Λ lam ; matArrow A ; rShift x` with `A`
injective in column-reduced echelon form, `x` in the canonical non-pivot complement
`IsCanonicalComplement A x`, `Λ > 0`, and `∀ j, lam j > 0`. -/
inductive NormalForm (n : ℕ) where
  | zero : NormalForm n
  | nonzero (k : ℕ) (A : Matrix (Fin n) (Fin k) (ZMod 2))
      (hA_inj : Function.Injective A.mulVec)
      (hA_cref : IsColumnReducedEchelon A)
      (x : QubitBasis n) (hx_comp : IsCanonicalComplement A x)
      (Λ : ℝ≥0) (hΛ : 0 < Λ)
      (lam : Fin (2 ^ k - 1) → ℝ≥0) (hlam : ∀ j, 0 < lam j) : NormalForm n

/-- Underlying `DecZX 0 n` state diagram of a canonical `NormalForm n`. -/
@[expose] noncomputable def NormalForm.toDiag {n : ℕ} : NormalForm n → DecZX 0 n
  | .zero => scaleDiag 0 (rZeroState n)
  | .nonzero _ A _ _ x _ Λ _ lam _ => seq (fnf Λ lam) (seq (matArrow A) (rShift x))

theorem interp_normalForm_zero {n : ℕ} (u : QubitBasis n) (z : QubitBasis 0) :
    (NormalForm.zero (n := n)).toDiag.interp u z = 0 := by
  simp [NormalForm.toDiag, interp_scaleDiag]

theorem interp_normalForm_nonzero {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (hA_inj : Function.Injective A.mulVec) (hA_cref : IsColumnReducedEchelon A)
    (x : QubitBasis n) (hx_comp : IsCanonicalComplement A x)
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (lam : Fin (2 ^ k - 1) → ℝ≥0) (hlam : ∀ j, 0 < lam j)
    (u : QubitBasis n) (z : QubitBasis 0) :
    (NormalForm.nonzero k A hA_inj hA_cref x hx_comp Λ hΛ lam hlam).toDiag.interp u z =
      ∑ y : QubitBasis k, if u = A.mulVec y + x then (fnf Λ lam).interp y 0 else 0 := by
  have hz : z = 0 := Subsingleton.elim z 0
  subst hz
  simp only [NormalForm.toDiag, interp_seq, interp_matArrow, interp_rShift, detMatNNReal_mul,
    Matrix.mul_apply, detMatNNReal_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

private theorem fnf_interp_pos {k : ℕ} {Λ : ℝ≥0} (hΛ : 0 < Λ)
    {lam : Fin (2 ^ k - 1) → ℝ≥0} (hlam : ∀ j, 0 < lam j) (y : QubitBasis k) :
    0 < (fnf Λ lam).interp y 0 := by
  rw [interp_fnf]
  exact mul_pos hΛ (Finset.prod_pos fun j _ ↦ pow_pos (hlam j) _)

private theorem normalForm_vecSupport_affine {n : ℕ} (nf : NormalForm n) :
    ∃ E : AffineSubspace (ZMod 2) (QubitBasis n),
      vecSupport (fun u ↦ nf.toDiag.interp u 0) = (E : Set (QubitBasis n)) := by
  cases nf with
  | zero =>
    refine ⟨⊥, ?_⟩
    ext u
    simp [mem_vecSupport, interp_normalForm_zero]
  | nonzero k A hA_inj _ x _ Λ hΛ lam hlam =>
    let V : Submodule (ZMod 2) (QubitBasis n) := Submodule.span (ZMod 2) (Set.range Aᵀ.row)
    refine ⟨AffineSubspace.mk' x V, ?_⟩
    ext u
    rw [mem_vecSupport, interp_normalForm_nonzero]
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk']
    have hmem : u -ᵥ x ∈ V ↔ ∃ y : QubitBasis k, u = A.mulVec y + x := by
      rw [← SetLike.mem_coe, ← range_mulVec_eq_span_transpose_row, Set.mem_range, vsub_eq_sub]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, by rw [hy, sub_add_cancel]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, by rw [add_sub_cancel_right]⟩
    rw [hmem]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun y _ ↦ by simp [hall y])
    · rintro ⟨y, rfl⟩
      rw [Finset.sum_eq_single y]
      · simpa using ne_of_gt (fnf_interp_pos hΛ hlam y)
      · intro y' _ hy'
        have hne : A.mulVec y + x ≠ A.mulVec y' + x := fun h ↦
          hy' (hA_inj (add_right_cancel h)).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim

namespace DiagramEq

/-! ### Affine equivalence of permutations and parameter extraction -/

/-- Every permutation diagram `permDiag σ` is diagrammatically equivalent to an affine diagram. -/
theorem exists_isAffine_permDiag {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ D : DecZX n n, IsAffine D ∧ permDiag σ ≋ D := by
  refine perm_induction_adjSwap
    (fun τ ↦ ∃ D : DecZX n n, IsAffine D ∧ permDiag τ ≋ D) ?_ ?_ ?_ σ
  · exact ⟨idDiag n, isAffine_idDiag n, perm_id n⟩
  · intro k hk
    let r : ℕ := n - (k + 2)
    have hn : k + (2 + r) = n := by omega
    refine ⟨castDiag hn hn (par (idDiag k) (par swap (idDiag r))),
      isAffine_castDiag hn hn (.par (isAffine_idDiag k) (.par .swap (isAffine_idDiag r))),
      permDiag_adjSwap_eq hk⟩
  · intro σ₁ σ₂ ⟨D₁, h1, heq1⟩ ⟨D₂, h2, heq2⟩
    exact ⟨seq D₂ D₁, .seq h2 h1, trans (symm (perm_comp σ₂ σ₁)) (seq_cong heq2 heq1)⟩

/-- Every four-block middle swap `midSwapBlock a b c d` is equivalent to an affine diagram. -/
theorem exists_isAffine_midSwapBlock (a b c d : ℕ) :
    ∃ D : DecZX ((a + b) + (c + d)) ((a + c) + (b + d)),
      IsAffine D ∧ midSwapBlock a b c d ≋ D := by
  obtain ⟨D, hD, heq⟩ := exists_isAffine_permDiag (midSwapPerm a b c d)
  have hcast : (a + b) + (c + d) = (a + c) + (b + d) := by omega
  refine ⟨castDiag rfl hcast D, isAffine_castDiag rfl hcast hD,
    trans (midSwapBlock_eq_permDiag a b c d) (castDiag_cong rfl hcast heq)⟩

/-- Splitting a tensor product of green states `gState μ₁ ⊗ gState μ₂` into `gState (append μ₁ μ₂)`.
-/
private def appendParam {a b : ℕ} (μ₁ : Fin a → ℝ≥0) (μ₂ : Fin b → ℝ≥0) : Fin (a + b) → ℝ≥0 :=
  fun i ↦ if hi : i.val < a then μ₁ ⟨i.val, hi⟩ else μ₂ ⟨i.val - a, by omega⟩

private theorem appendParam_pos {a b : ℕ} {μ₁ : Fin a → ℝ≥0} {μ₂ : Fin b → ℝ≥0}
    (h1 : ∀ i, 0 < μ₁ i) (h2 : ∀ j, 0 < μ₂ j) (i : Fin (a + b)) :
    0 < appendParam μ₁ μ₂ i := by
  dsimp only [appendParam]
  split_ifs
  · exact h1 _
  · exact h2 _

private theorem gState_add {a b : ℕ} (μ₁ : Fin a → ℝ≥0) (μ₂ : Fin b → ℝ≥0) :
    castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ₁) (gState μ₂)) ≋
      gState (appendParam μ₁ μ₂) := by
  induction b with
  | zero =>
    have hμ : appendParam μ₁ μ₂ = μ₁ := by
      funext i
      have hlt : i.val < a := i.isLt
      simp only [appendParam, hlt, ↓reduceDIte]
      exact congrArg μ₁ (Fin.ext rfl)
    rw [hμ]
    exact par_empty_right (gState μ₁)
  | succ b ih =>
    let μ₂' : Fin b → ℝ≥0 := fun j ↦ μ₂ (Fin.castAdd 1 j)
    have hinit : (fun i : Fin (a + b) ↦ appendParam μ₁ μ₂ (Fin.castAdd 1 i)) =
        appendParam μ₁ μ₂' := by
      funext i
      simp only [appendParam, Fin.val_castAdd, μ₂']
      split_ifs with h
      · rfl
      · rfl
    have hlast : appendParam μ₁ μ₂ (Fin.natAdd (a + b) (0 : Fin 1)) = μ₂ (Fin.natAdd b 0) := by
      have hnot : ¬ (a + b + 0 < a) := by omega
      simp only [appendParam, Fin.val_natAdd, Fin.val_zero, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
    have hg_step : gState (appendParam μ₁ μ₂) =
        castDiag (by omega : 0 + 0 = 0) rfl
          (par (gState (appendParam μ₁ μ₂')) (gSpider 0 1 (μ₂ (Fin.natAdd b 0)))) := by
      change castDiag (by omega : 0 + 0 = 0) rfl
        (par (gState fun i : Fin (a + b) ↦ appendParam μ₁ μ₂ (Fin.castAdd 1 i))
          (gSpider 0 1 (appendParam μ₁ μ₂ (Fin.natAdd (a + b) (0 : Fin 1))))) = _
      rw [hinit, hlast]
    rw [hg_step]
    have hpa := symm (par_assoc (gState μ₁) (gState μ₂') (gSpider 0 1 (μ₂ (Fin.natAdd b 0))))
    have hc := castDiag_cong (by omega : 0 + (0 + 0) = 0) (rfl : a + (b + 1) = (a + b) + 1) hpa
    rw [castDiag_comp] at hc
    have hL : castDiag (by omega : 0 + (0 + 0) = 0) rfl
          (par (gState μ₁) (par (gState μ₂') (gSpider 0 1 (μ₂ (Fin.natAdd b 0))))) =
        castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ₁) (gState μ₂)) := rfl
    have hR : castDiag (by omega : (0 + 0) + 0 = 0) rfl
          (par (par (gState μ₁) (gState μ₂')) (gSpider 0 1 (μ₂ (Fin.natAdd b 0)))) =
        castDiag (by omega : 0 + 0 = 0) rfl
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ₁) (gState μ₂')))
            (gSpider 0 1 (μ₂ (Fin.natAdd b 0)))) := rfl
    rw [hL, hR] at hc
    exact trans hc (castDiag_cong (by omega : 0 + 0 = 0) rfl (par_cong (ih μ₂') (refl _)))

private theorem extract_of_isAffine {n m : ℕ} {D : DecZX n m} (hD : IsAffine D) :
    ∃ (p : ℕ) (μ : Fin p → ℝ≥0) (L : DecZX (p + n) m),
      (∀ i, 0 < μ i) ∧ IsAffine L ∧
      D ≋ seq (castDiag (Nat.zero_add n) rfl (par (gState μ) (idDiag n))) L := by
  refine ⟨0, Fin.elim0, castDiag (Nat.zero_add n).symm rfl D, fun i ↦ i.elim0,
    isAffine_castDiag _ _ hD, ?_⟩
  have hL : castDiag (Nat.zero_add n) rfl (par (gState Fin.elim0) (idDiag n)) ≋
      castDiag rfl (Nat.zero_add n).symm (idDiag n) := by
    have h := par_empty_left (idDiag n)
    have hc := castDiag_cong rfl (Nat.zero_add n).symm h
    rw [castDiag_comp] at hc
    exact hc
  have hseq : seq (castDiag rfl (Nat.zero_add n).symm (idDiag n))
        (castDiag (Nat.zero_add n).symm rfl D) = seq (idDiag n) D := by
    rw [seq_castDiag_mid (Nat.zero_add n).symm, castDiag_comp]
    rfl
  exact trans (symm (seq_id_left D)) (by rw [← hseq]; exact seq_cong (symm hL) (refl _))

/-- Parameter extraction (`main.tex:449-453`): every decohered ZX-diagram `D : n → m` can be
rewritten into a tensor product of strictly positive green states `gState μ` alongside `idDiag n`,
followed by an affine diagram `L : p + n → m`. -/
theorem extract_params : ∀ {n m : ℕ} (D : DecZX n m),
    ∃ (p : ℕ) (μ : Fin p → ℝ≥0) (L : DecZX (p + n) m),
      (∀ i, 0 < μ i) ∧ IsAffine L ∧
      D ≋ seq (castDiag (Nat.zero_add n) rfl (par (gState μ) (idDiag n))) L
  | _, _, empty => extract_of_isAffine .empty
  | _, _, wire => extract_of_isAffine .wire
  | _, _, swap => extract_of_isAffine .swap
  | _, _, cup => extract_of_isAffine .cup
  | _, _, cap => extract_of_isAffine .cap
  | _, _, scalar s => extract_of_isAffine (.scalar s)
  | n, m, gSpider _ _ μ => by
    by_cases hμ : μ = 0
    · subst hμ
      let L0 : DecZX n m :=
        seq (castDiag (Nat.zero_add n) rfl
          (par (scaleDiag (2 : ℝ≥0)⁻¹ (rSpider 0 1 Prob.zero)) (idDiag n)))
          (gSpider (1 + n) m 1)
      have hL0_aff : IsAffine L0 :=
        .seq (isAffine_castDiag _ _ (.par (isAffine_scaleDiag _ (.rSpider_zero 0 1))
          (isAffine_idDiag n))) (.gSpider _ _)
      have hEq : gSpider n m 0 ≋ L0 :=
        trans (gSpider_extract_param n m 0)
          (seq_cong (castDiag_cong _ _ (par_cong gSpider_zero_one_zero (refl _))) (refl _))
      obtain ⟨p, μ', L, hpos, haff, heqL⟩ := extract_of_isAffine hL0_aff
      exact ⟨p, μ', L, hpos, haff, trans hEq heqL⟩
    · have hμ_pos : 0 < μ := pos_iff_ne_zero.mpr hμ
      have hg1 : gSpider 0 1 μ ≋ gState (fun _ : Fin 1 ↦ μ) := symm (par_empty_left (gSpider 0 1 μ))
      exact ⟨1, fun _ ↦ μ, gSpider (1 + n) m 1, fun _ ↦ hμ_pos, .gSpider _ _,
        trans (gSpider_extract_param n m μ)
          (seq_cong (castDiag_cong _ _ (par_cong hg1 (refl _))) (refl _))⟩
  | n, m, rSpider _ _ q => by
    by_cases hq0 : q = Prob.zero
    · subst hq0; exact extract_of_isAffine (.rSpider_zero n m)
    · by_cases hq1 : q = Prob.one
      · subst hq1; exact extract_of_isAffine (.rSpider_one n m)
      · have hq_pos : 0 < q.val := pos_iff_ne_zero.mpr fun h0 ↦
          hq0 (Prob.ext (by rw [h0, Prob.zero_val]))
        have hqc_pos : 0 < q.compl.val := pos_iff_ne_zero.mpr fun h0 ↦ by
          apply hq1; apply Prob.ext
          have h1 := q.add_compl_val; rw [h0, add_zero] at h1; rw [Prob.one_val]; exact h1
        set ν : ℝ≥0 := q.val / q.compl.val
        have hν_pos : 0 < ν := div_pos hq_pos hqc_pos
        have hg1 : gSpider 0 1 ν ≋ gState (fun _ : Fin 1 ↦ ν) :=
          symm (par_empty_left (gSpider 0 1 ν))
        have hstep : rSpider n m q ≋
            seq (castDiag (Nat.zero_add n) rfl (par (gState (fun _ : Fin 1 ↦ ν)) (idDiag n)))
              (scaleDiag (2 * q.compl.val) (rSpider (1 + n) m Prob.zero)) := by
          calc rSpider n m q
              ≋ seq (castDiag (Nat.zero_add n) rfl (par (rSpider 0 1 q) (idDiag n)))
                  (rSpider (1 + n) m Prob.zero) := rSpider_extract_param n m q
            _ ≋ seq (castDiag (Nat.zero_add n) rfl
                    (par (scaleDiag (2 * q.compl.val) (gSpider 0 1 ν)) (idDiag n)))
                  (rSpider (1 + n) m Prob.zero) :=
                seq_cong (castDiag_cong _ _ (par_cong (rule_m_rev hq1) (refl _))) (refl _)
            _ ≋ seq (scaleDiag (2 * q.compl.val)
                    (castDiag (Nat.zero_add n) rfl (par (gSpider 0 1 ν) (idDiag n))))
                  (rSpider (1 + n) m Prob.zero) := by
                have h := castDiag_cong (Nat.zero_add n) rfl
                  (scaleDiag_par_left (2 * q.compl.val) (gSpider 0 1 ν) (idDiag n))
                rw [scaleDiag_cast] at h
                exact seq_cong h (refl _)
            _ ≋ scaleDiag (2 * q.compl.val)
                  (seq (castDiag (Nat.zero_add n) rfl (par (gSpider 0 1 ν) (idDiag n)))
                    (rSpider (1 + n) m Prob.zero)) := scaleDiag_seq_left _ _ _
            _ ≋ seq (castDiag (Nat.zero_add n) rfl (par (gSpider 0 1 ν) (idDiag n)))
                  (scaleDiag (2 * q.compl.val) (rSpider (1 + n) m Prob.zero)) :=
                symm (scaleDiag_seq_right _ _ _)
            _ ≋ seq (castDiag (Nat.zero_add n) rfl (par (gState (fun _ : Fin 1 ↦ ν)) (idDiag n)))
                  (scaleDiag (2 * q.compl.val) (rSpider (1 + n) m Prob.zero)) :=
                seq_cong (castDiag_cong _ _ (par_cong hg1 (refl _))) (refl _)
        exact ⟨1, fun _ ↦ ν, scaleDiag (2 * q.compl.val) (rSpider (1 + n) m Prob.zero),
          fun _ ↦ hν_pos, isAffine_scaleDiag _ (.rSpider_zero _ _), hstep⟩
  | _, _, @par n₁ m₁ n₂ m₂ D₁ D₂ => by
    obtain ⟨p₁, μ₁, L₁, hpos₁, haff₁, hD₁⟩ := extract_params D₁
    obtain ⟨p₂, μ₂, L₂, hpos₂, haff₂, hD₂⟩ := extract_params D₂
    obtain ⟨S, hS_aff, hS_eq⟩ := exists_isAffine_midSwapBlock p₁ p₂ n₁ n₂
    have hfront :
        par (castDiag (Nat.zero_add n₁) rfl (par (gState μ₁) (idDiag n₁)))
          (castDiag (Nat.zero_add n₂) rfl (par (gState μ₂) (idDiag n₂))) ≋
        seq (castDiag (Nat.zero_add (n₁ + n₂)) rfl
            (par (gState (appendParam μ₁ μ₂)) (idDiag (n₁ + n₂))))
          (midSwapBlock p₁ p₂ n₁ n₂) := by
      have hnat := symm (midSwapBlock_nat (gState μ₁) (gState μ₂) (idDiag n₁) (idDiag n₂))
      have hms0 : midSwapBlock 0 0 n₁ n₂ ≋
          castDiag rfl (by omega : (0 + 0) + (n₁ + n₂) = (0 + n₁) + (0 + n₂))
            (idDiag ((0 + 0) + (n₁ + n₂))) := midSwapBlock_zero_b 0 n₁ n₂
      have h1 := trans (seq_cong (symm hms0) (refl _)) hnat
      have hleft_id :
          seq (castDiag rfl (by omega : (0 + 0) + (n₁ + n₂) = (0 + n₁) + (0 + n₂))
              (idDiag ((0 + 0) + (n₁ + n₂))))
            (par (par (gState μ₁) (idDiag n₁)) (par (gState μ₂) (idDiag n₂))) ≋
          castDiag (by omega : (0 + n₁) + (0 + n₂) = (0 + 0) + (n₁ + n₂)) rfl
            (par (par (gState μ₁) (idDiag n₁)) (par (gState μ₂) (idDiag n₂))) := by
        rw [seq_castDiag_mid (by omega : (0 + 0) + (n₁ + n₂) = (0 + n₁) + (0 + n₂))]
        exact seq_id_left _
      have h2 := trans (symm hleft_id) h1
      have hc := castDiag_cong (by omega : (0 + 0) + (n₁ + n₂) = n₁ + n₂) rfl h2
      rw [castDiag_comp, castDiag_seq (by omega : (0 + 0) + (n₁ + n₂) = n₁ + n₂) rfl rfl] at hc
      have hpc : castDiag (by omega : (0 + n₁) + (0 + n₂) = n₁ + n₂) rfl
            (par (par (gState μ₁) (idDiag n₁)) (par (gState μ₂) (idDiag n₂))) =
          par (castDiag (Nat.zero_add n₁) rfl (par (gState μ₁) (idDiag n₁)))
            (castDiag (Nat.zero_add n₂) rfl (par (gState μ₂) (idDiag n₂))) :=
        castDiag_par (Nat.zero_add n₁) rfl (Nat.zero_add n₂) rfl
          (par (gState μ₁) (idDiag n₁)) (par (gState μ₂) (idDiag n₂))
      rw [hpc] at hc
      have hg : castDiag (by omega : (0 + 0) + (n₁ + n₂) = n₁ + n₂) rfl
            (par (par (gState μ₁) (gState μ₂)) (par (idDiag n₁) (idDiag n₂))) ≋
          castDiag (Nat.zero_add (n₁ + n₂)) rfl
            (par (gState (appendParam μ₁ μ₂)) (idDiag (n₁ + n₂))) := by
        have hpg : castDiag (by omega : (0 + 0) + (n₁ + n₂) = 0 + (n₁ + n₂)) rfl
              (par (par (gState μ₁) (gState μ₂)) (par (idDiag n₁) (idDiag n₂))) =
            par (castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ₁) (gState μ₂)))
              (par (idDiag n₁) (idDiag n₂)) :=
          castDiag_par (by omega : 0 + 0 = 0) rfl rfl rfl
            (par (gState μ₁) (gState μ₂)) (par (idDiag n₁) (idDiag n₂))
        have hstep := castDiag_cong (Nat.zero_add (n₁ + n₂)) rfl
          (par_cong (gState_add μ₁ μ₂) (idDiag_add n₁ n₂))
        rw [← hpg, castDiag_comp] at hstep
        exact hstep
      exact trans hc (seq_cong hg (refl _))
    refine ⟨p₁ + p₂, appendParam μ₁ μ₂, seq S (par L₁ L₂),
      appendParam_pos hpos₁ hpos₂, .seq hS_aff (.par haff₁ haff₂), ?_⟩
    calc par D₁ D₂
        ≋ par (seq (castDiag (Nat.zero_add n₁) rfl (par (gState μ₁) (idDiag n₁))) L₁)
            (seq (castDiag (Nat.zero_add n₂) rfl (par (gState μ₂) (idDiag n₂))) L₂) :=
          par_cong hD₁ hD₂
      _ ≋ seq (par (castDiag (Nat.zero_add n₁) rfl (par (gState μ₁) (idDiag n₁)))
              (castDiag (Nat.zero_add n₂) rfl (par (gState μ₂) (idDiag n₂))))
            (par L₁ L₂) := symm (interchange _ _ _ _)
      _ ≋ seq (seq (castDiag (Nat.zero_add (n₁ + n₂)) rfl
              (par (gState (appendParam μ₁ μ₂)) (idDiag (n₁ + n₂))))
            (midSwapBlock p₁ p₂ n₁ n₂)) (par L₁ L₂) := seq_cong hfront (refl _)
      _ ≋ seq (castDiag (Nat.zero_add (n₁ + n₂)) rfl
            (par (gState (appendParam μ₁ μ₂)) (idDiag (n₁ + n₂))))
          (seq S (par L₁ L₂)) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_cong hS_eq (refl _)))
  | _, _, @seq n k m D₁ D₂ => by
    obtain ⟨p₁, μ₁, L₁, hpos₁, haff₁, hD₁⟩ := extract_params D₁
    obtain ⟨p₂, μ₂, L₂, hpos₂, haff₂, hD₂⟩ := extract_params D₂
    have hslide : seq D₁ (castDiag (Nat.zero_add k) rfl (par (gState μ₂) (idDiag k))) ≋
        castDiag (Nat.zero_add n) rfl (par (gState μ₂) D₁) := by
      have h1 : seq (par empty D₁) (par (gState μ₂) (idDiag k)) ≋ par (gState μ₂) D₁ :=
        trans (interchange empty D₁ (gState μ₂) (idDiag k))
          (par_cong (seq_id_left (gState μ₂)) (seq_id_right D₁))
      have hc := castDiag_cong (Nat.zero_add n) rfl h1
      rw [castDiag_seq (Nat.zero_add n) (Nat.zero_add k) rfl] at hc
      exact trans (seq_cong (symm (par_empty_left D₁)) (refl _)) hc
    have hsplit : castDiag (Nat.zero_add n) rfl (par (gState μ₂) D₁) ≋
        seq (castDiag (Nat.zero_add n) rfl
            (par (gState (appendParam μ₂ μ₁)) (idDiag n)))
          (castDiag (Nat.add_assoc p₂ p₁ n).symm rfl (par (idDiag p₂) L₁)) := by
      have h1 : par (gState μ₂)
            (seq (castDiag (Nat.zero_add n) rfl (par (gState μ₁) (idDiag n))) L₁) ≋
          seq (par (gState μ₂) (castDiag (Nat.zero_add n) rfl (par (gState μ₁) (idDiag n))))
            (par (idDiag p₂) L₁) :=
        trans (par_cong (symm (seq_id_right (gState μ₂))) (refl _)) (symm (interchange _ _ _ _))
      have hc1 := castDiag_cong (Nat.zero_add n) rfl h1
      rw [castDiag_seq (Nat.zero_add n) rfl rfl] at hc1
      have h2 : castDiag (Nat.zero_add n) rfl
            (par (gState μ₂) (castDiag (Nat.zero_add n) rfl (par (gState μ₁) (idDiag n)))) ≋
          castDiag (Nat.zero_add n) (Nat.add_assoc p₂ p₁ n)
            (par (gState (appendParam μ₂ μ₁)) (idDiag n)) := by
        have hpc := castDiag_par (rfl : 0 = 0) (rfl : p₂ = p₂) (Nat.zero_add n) rfl
          (gState μ₂) (par (gState μ₁) (idDiag n))
        rw [castDiag_rfl] at hpc
        have hpa := symm (par_assoc (gState μ₂) (gState μ₁) (idDiag n))
        have hc := castDiag_cong (by omega : 0 + (0 + n) = n) rfl hpa
        rw [castDiag_comp] at hc
        rw [← hpc, castDiag_comp]
        have hpg : castDiag (by omega : (0 + 0) + n = 0 + n) rfl
              (par (par (gState μ₂) (gState μ₁)) (idDiag n)) =
            par (castDiag (by omega : 0 + 0 = 0) rfl (par (gState μ₂) (gState μ₁))) (idDiag n) := by
          have hp := castDiag_par (by omega : 0 + 0 = 0) rfl rfl rfl
            (par (gState μ₂) (gState μ₁)) (idDiag n)
          rw [castDiag_rfl] at hp
          exact hp
        have hst := castDiag_cong (Nat.zero_add n) (Nat.add_assoc p₂ p₁ n)
          (par_cong (gState_add μ₂ μ₁) (refl (idDiag n)))
        rw [← hpg, castDiag_comp] at hst
        exact trans hc hst
      have hcast_mid :
          seq (castDiag (Nat.zero_add n) (Nat.add_assoc p₂ p₁ n)
              (par (gState (appendParam μ₂ μ₁)) (idDiag n)))
            (par (idDiag p₂) L₁) =
          seq (castDiag (Nat.zero_add n) rfl (par (gState (appendParam μ₂ μ₁)) (idDiag n)))
            (castDiag (Nat.add_assoc p₂ p₁ n).symm rfl (par (idDiag p₂) L₁)) := by
        have hcomp : castDiag (Nat.zero_add n) (Nat.add_assoc p₂ p₁ n)
              (par (gState (appendParam μ₂ μ₁)) (idDiag n)) =
            castDiag rfl (Nat.add_assoc p₂ p₁ n)
              (castDiag (Nat.zero_add n) rfl (par (gState (appendParam μ₂ μ₁)) (idDiag n))) := by
          rw [castDiag_comp]
        rw [hcomp, seq_castDiag_mid (Nat.add_assoc p₂ p₁ n)]
      exact trans (castDiag_cong (Nat.zero_add n) rfl (par_cong (refl _) hD₁))
        (trans hc1 (by rw [← hcast_mid]; exact seq_cong h2 (refl _)))
    refine ⟨p₂ + p₁, appendParam μ₂ μ₁,
      seq (castDiag (Nat.add_assoc p₂ p₁ n).symm rfl (par (idDiag p₂) L₁)) L₂,
      appendParam_pos hpos₂ hpos₁,
      .seq (isAffine_castDiag _ _ (.par (isAffine_idDiag p₂) haff₁)) haff₂, ?_⟩
    calc seq D₁ D₂
        ≋ seq D₁ (seq (castDiag (Nat.zero_add k) rfl (par (gState μ₂) (idDiag k))) L₂) :=
          seq_cong (refl D₁) hD₂
      _ ≋ seq (seq D₁ (castDiag (Nat.zero_add k) rfl (par (gState μ₂) (idDiag k)))) L₂ :=
          symm (seq_assoc _ _ _)
      _ ≋ seq (castDiag (Nat.zero_add n) rfl (par (gState μ₂) D₁)) L₂ := seq_cong hslide (refl L₂)
      _ ≋ seq (seq (castDiag (Nat.zero_add n) rfl (par (gState (appendParam μ₂ μ₁)) (idDiag n)))
              (castDiag (Nat.add_assoc p₂ p₁ n).symm rfl (par (idDiag p₂) L₁))) L₂ :=
          seq_cong hsplit (refl L₂)
      _ ≋ seq (castDiag (Nat.zero_add n) rfl (par (gState (appendParam μ₂ μ₁)) (idDiag n)))
            (seq (castDiag (Nat.add_assoc p₂ p₁ n).symm rfl (par (idDiag p₂) L₁)) L₂) :=
          seq_assoc _ _ _

/-! ### Proposition 14 (`prop:diagtonf`, `main.tex:451-453`) -/

/-- Proposition 14 (`prop:diagtonf`, `main.tex:451-453`): every state diagram `D : DecZX 0 n` can
be rewritten into a canonical `NormalForm n`. -/
theorem prop_diagtonf {n : ℕ} (D : DecZX 0 n) :
    ∃ nf : NormalForm n, D ≋ nf.toDiag := by
  obtain ⟨p, μ, L, hμ_pos, hL_aff, hD⟩ := extract_params D
  let L' : DecZX p n := castDiag (Nat.add_zero p) rfl L
  have hL'_aff : IsAffine L' := isAffine_castDiag (Nat.add_zero p) rfl hL_aff
  have hD_seq : D ≋ seq (gState μ) L' := by
    have hfront : castDiag (Nat.zero_add 0) rfl (par (gState μ) (idDiag 0)) ≋
        castDiag rfl (Nat.add_zero p).symm (gState μ) := by
      have h := par_empty_right (gState μ)
      have hc := castDiag_cong rfl (Nat.add_zero p).symm h
      rw [castDiag_comp] at hc
      exact hc
    have hmid : seq (castDiag rfl (Nat.add_zero p).symm (gState μ)) L = seq (gState μ) L' := by
      rw [seq_castDiag_mid (Nat.add_zero p).symm]
    exact trans hD (by rw [← hmid]; exact seq_cong hfront (refl L))
  let Λ₀ : ℝ≥0 := ((2 : ℝ≥0) ^ p)⁻¹
  let lam₀ : Fin (2 ^ p - 1) → ℝ≥0 := fun k ↦
    ∏ i : Fin p, if Pi.single i (1 : ZMod 2) = (nonzeroBasisEquiv p k).1 then μ i else 1
  have hΛ₀ : 0 < Λ₀ := inv_pos.mpr (pow_pos (by norm_num) p)
  have hlam₀ : ∀ j, 0 < lam₀ j := fun k ↦ Finset.prod_pos fun i _ ↦ by
    split_ifs
    · exact hμ_pos i
    · exact zero_lt_one
  have hD_fnf : D ≋ seq (fnf Λ₀ lam₀) L' :=
    trans hD_seq (seq_cong (gState_eq_fnf μ) (refl L'))
  rcases fnf_seq_isAffine Λ₀ hΛ₀ lam₀ hlam₀ hL'_aff with hzero | hpos
  · exact ⟨.zero, trans hD_fnf hzero⟩
  · obtain ⟨k, Λ₁, lam₁, A₁, x₁, hΛ₁, hlam₁, hA₁_inj, hpos_eq⟩ := hpos
    obtain ⟨A, U, hA_inj, hA_cref, hU, hAU⟩ := exists_isUnit_mul_cref hA₁_inj
    have hUinv : IsUnit U⁻¹ := isUnit_inv hU
    have hA₁_eq : A₁ = A * U⁻¹ := by
      have hd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
      rw [← hAU, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hd, Matrix.mul_one]
    let lam₂ : Fin (2 ^ k - 1) → ℝ≥0 := lam₁ ∘ subsetPerm hUinv
    have hlam₂ : ∀ j, 0 < lam₂ j := fun j ↦ hlam₁ _
    have hstep1 : seq (fnf Λ₁ lam₁) (seq (matArrow A₁) (rShift x₁)) ≋
        seq (fnf Λ₁ lam₂) (seq (matArrow A) (rShift x₁)) := by
      have hma : matArrow A₁ ≋ seq (matArrow U⁻¹) (matArrow A) := by
        rw [hA₁_eq]; exact symm (matArrow_mul A U⁻¹)
      calc seq (fnf Λ₁ lam₁) (seq (matArrow A₁) (rShift x₁))
          ≋ seq (fnf Λ₁ lam₁) (seq (seq (matArrow U⁻¹) (matArrow A)) (rShift x₁)) :=
            seq_cong (refl _) (seq_cong hma (refl _))
        _ ≋ seq (seq (fnf Λ₁ lam₁) (matArrow U⁻¹)) (seq (matArrow A) (rShift x₁)) :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (fnf Λ₁ lam₂) (seq (matArrow A) (rShift x₁)) :=
            seq_cong (prop_perm Λ₁ lam₁ hUinv) (refl _)
    obtain ⟨⟨x, y⟩, ⟨hx_comp, hx₁_eq⟩, _⟩ :=
      exists_unique_canonicalComplement_decomp hA_inj hA_cref x₁
    let Λ₃ : ℝ≥0 :=
      Λ₁ * ∏ j : Fin (2 ^ k - 1), if ((subsetMat k)ᵀ.mulVec y) j = 0 then 1 else lam₂ j
    let lam₃ : Fin (2 ^ k - 1) → ℝ≥0 :=
      fun j ↦ if ((subsetMat k)ᵀ.mulVec y) j = 0 then lam₂ j else (lam₂ j)⁻¹
    have hΛ₃ : 0 < Λ₃ := mul_pos hΛ₁ (Finset.prod_pos fun j _ ↦ by
      split_ifs; exacts [zero_lt_one, hlam₂ j])
    have hlam₃ : ∀ j, 0 < lam₃ j := fun j ↦ by
      dsimp only [lam₃]; split_ifs
      · exact hlam₂ j
      · exact inv_pos.mpr (hlam₂ j)
    have hstep2 : seq (fnf Λ₁ lam₂) (seq (matArrow A) (rShift x₁)) ≋
        seq (fnf Λ₃ lam₃) (seq (matArrow A) (rShift x)) := by
      have hrx : rShift x₁ ≋ seq (rShift (A.mulVec y)) (rShift x) := by
        rw [hx₁_eq, add_comm]; exact symm (rShift_add (A.mulVec y) x)
      calc seq (fnf Λ₁ lam₂) (seq (matArrow A) (rShift x₁))
          ≋ seq (fnf Λ₁ lam₂) (seq (matArrow A) (seq (rShift (A.mulVec y)) (rShift x))) :=
            seq_cong (refl _) (seq_cong (refl _) hrx)
        _ ≋ seq (fnf Λ₁ lam₂) (seq (seq (matArrow A) (rShift (A.mulVec y))) (rShift x)) :=
            seq_cong (refl _) (symm (seq_assoc _ _ _))
        _ ≋ seq (fnf Λ₁ lam₂) (seq (seq (rShift y) (matArrow A)) (rShift x)) :=
            seq_cong (refl _) (seq_cong (symm (matArrow_rShift A y)) (refl _))
        _ ≋ seq (seq (fnf Λ₁ lam₂) (rShift y)) (seq (matArrow A) (rShift x)) :=
            trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _))
        _ ≋ seq (fnf Λ₃ lam₃) (seq (matArrow A) (rShift x)) :=
            seq_cong (fnf_rShift Λ₁ lam₂ (fun j ↦ ne_of_gt (hlam₂ j)) y) (refl _)
    exact ⟨.nonzero k A hA_inj hA_cref x hx_comp Λ₃ hΛ₃ lam₃ hlam₃,
      trans hD_fnf (trans hpos_eq (trans hstep1 hstep2))⟩

end DiagramEq

/-! ### Proposition 16 (`prop:uniquenf`, `main.tex:465-467`) -/

/-- Proposition 16 (`prop:uniquenf`, `main.tex:465-467`): every vector `v : 𝔽₂ⁿ → ℝ≥0` of affine
support (including `v = 0` with empty support) has a unique canonical normal form
`nf : NormalForm n` whose interpretation equals `v`. -/
theorem prop_uniquenf {n : ℕ} (v : QubitBasis n → ℝ≥0)
    (haff : ∃ E : AffineSubspace (ZMod 2) (QubitBasis n),
      vecSupport v = (E : Set (QubitBasis n))) :
    ∃! nf : NormalForm n, ∀ u z, nf.toDiag.interp u z = v u := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨.zero, fun u z ↦ interp_normalForm_zero u z, ?_⟩
    intro nf hnf
    cases nf with
    | zero => rfl
    | nonzero k A hA_inj hA_cref x hx_comp Λ hΛ lam hlam =>
      have hx := hnf x 0
      rw [interp_normalForm_nonzero] at hx
      have hsum : (∑ y : QubitBasis k,
          if x = A.mulVec y + x then (fnf Λ lam).interp y 0 else 0) = (fnf Λ lam).interp 0 0 := by
        rw [Finset.sum_eq_single (0 : QubitBasis k)]
        · simp
        · intro y _ hy
          have hne : x ≠ A.mulVec y + x := fun heq ↦ by
            have h0 : A.mulVec y = A.mulVec 0 := by
              rw [Matrix.mulVec_zero]
              exact add_right_cancel (b := x) (by simpa using heq.symm)
            exact hy (hA_inj h0)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum] at hx
      exact absurd hx (ne_of_gt (fnf_interp_pos hΛ hlam 0))
  · obtain ⟨⟨k, A, x, u, hA_inj, hA_cref, hx_comp, hu_pos, hv_eq⟩, hparam_uniq⟩ :=
      prop_paramaff hv haff
    obtain ⟨⟨⟨Λ, hΛ⟩, ⟨lam, hlam⟩⟩, hfnf_eq, hfnf_uniq⟩ := prop_uniquefnf u hu_pos
    let nf₀ : NormalForm n := .nonzero k A hA_inj hA_cref x hx_comp Λ hΛ lam hlam
    refine ⟨nf₀, fun w z ↦ ?_, ?_⟩
    · rw [interp_normalForm_nonzero]
      have hcongr : (∑ y : QubitBasis k, if w = A.mulVec y + x then (fnf Λ lam).interp y 0 else 0) =
          ∑ y : QubitBasis k, if w = A.mulVec y + x then u y else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hfnf_eq y]
      rw [hcongr, ← hv_eq w]
    · intro nf hnf
      cases nf with
      | zero =>
        exfalso
        apply hv
        funext w
        have hw := hnf w 0
        rw [interp_normalForm_zero] at hw
        exact hw.symm
      | nonzero k' A' hA'_inj hA'_cref x' hx'_comp Λ' hΛ' lam' hlam' =>
        let u' : QubitBasis k' → ℝ≥0 := fun y ↦ (fnf Λ' lam').interp y 0
        have hu'_pos : ∀ y, 0 < u' y := fun y ↦ fnf_interp_pos hΛ' hlam' y
        have hv'_eq : ∀ w, v w = ∑ y : QubitBasis k', if w = A'.mulVec y + x' then u' y else 0 :=
          fun w ↦ by
            have hw := (hnf w 0).symm
            rw [interp_normalForm_nonzero] at hw
            exact hw
        obtain ⟨hk, hA_eq, hx_eq, hu_eq⟩ :=
          hparam_uniq hA_inj hA_cref hx_comp hu_pos hv_eq
            hA'_inj hA'_cref hx'_comp hu'_pos hv'_eq
        subst hk
        rw [show A'.reindex (Equiv.refl _) (finCongr (rfl : k = k)) = A' by ext i j; simp] at hA_eq
        subst hA_eq
        subst hx_eq
        have hu'_fnf : ∀ y, (fnf Λ' lam').interp y 0 = u y := fun y ↦ by
          have hy := hu_eq y
          have hcb : castBasis (rfl : k = k) y = y := by funext i; rw [castBasis_apply]; rfl
          rw [hcb] at hy
          exact hy.symm
        let p' : { Λ : ℝ≥0 // 0 < Λ } × { lam : Fin (2 ^ k - 1) → ℝ≥0 // ∀ j, 0 < lam j } :=
          (⟨Λ', hΛ'⟩, ⟨lam', hlam'⟩)
        have hpair := hfnf_uniq p' hu'_fnf
        have hΛ_eq : Λ' = Λ := congrArg (fun p ↦ p.1.1) hpair
        have hlam_eq : lam' = lam := congrArg (fun p ↦ p.2.1) hpair
        subst hΛ_eq
        subst hlam_eq
        rfl

/-! ### Theorem 1 (`thm`, `main.tex:471-473`): Characterization, Universality, Completeness -/

/-- Part 1 of Theorem 1 (`thm`, `main.tex:471-473`): every decohered ZX-diagram interprets as a
nonnegative matrix of affine support. -/
theorem decZX_interp_hasAffineSupport {n m : ℕ} (D : DecZX n m) :
    HasAffineSupport D.interp := by
  obtain ⟨nf, hnf⟩ := DiagramEq.prop_diagtonf (nameDiag D)
  have hsound := hnf.sound
  obtain ⟨E, hE⟩ := normalForm_vecSupport_affine nf
  rw [hasAffineSupport_iff]
  refine ⟨E, ?_⟩
  rw [matSupport_eq_vecSupport_nameDiag D, ← hE]
  congr 1
  funext w
  exact (congrFun (congrFun hsound w) 0).symm

/-- Part 2 of Theorem 1 (`thm`, `main.tex:471-473`, Universality): every matrix
`M ∈ M_{2^m × 2^n}(ℝ≥0)` with affine support is the interpretation of a decohered ZX-diagram. -/
theorem decZX_universal {n m : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0)
    (hM : HasAffineSupport M) :
    ∃ D : DecZX n m, D.interp = M := by
  let v : QubitBasis (m + n) → ℝ≥0 :=
    fun w ↦ ((2 : ℝ≥0) ^ n)⁻¹ * M (splitBasis m n w).1 (splitBasis m n w).2
  have hv_supp : vecSupport v = matSupport M := by
    ext w
    rw [mem_vecSupport, mem_matSupport]
    have h2 : ((2 : ℝ≥0) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
    simp only [v, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h2, h⟩⟩
  obtain ⟨E, hE⟩ := (hasAffineSupport_iff M).mp hM
  have hv_aff : ∃ E : AffineSubspace (ZMod 2) (QubitBasis (m + n)),
      vecSupport v = (E : Set (QubitBasis (m + n))) := ⟨E, hv_supp.trans hE.symm⟩
  obtain ⟨nf, hnf, _⟩ := prop_uniquenf v hv_aff
  refine ⟨unnameDiag nf.toDiag, ?_⟩
  ext u z
  rw [interp_unnameDiag, hnf ((splitBasis m n).symm (u, z)) 0]
  simp only [v, Equiv.apply_symm_apply]
  have h2 : (2 : ℝ≥0) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]

/-- Part 3 of Theorem 1 (`thm`, `main.tex:471-473`, Completeness): two decohered ZX-diagrams with
the same matrix interpretation are provably equivalent in `DecZX.DiagramEq`. -/
theorem decZX_complete {n m : ℕ} {D₁ D₂ : DecZX n m} (h : D₁.interp = D₂.interp) :
    D₁ ≋ D₂ := by
  rw [(DiagramEq.prop_mapstate D₁ D₂).1]
  have hname : (nameDiag D₁).interp = (nameDiag D₂).interp :=
    (DiagramEq.prop_mapstate D₁ D₂).2.mp h
  obtain ⟨nf₁, hnf₁⟩ := DiagramEq.prop_diagtonf (nameDiag D₁)
  obtain ⟨nf₂, hnf₂⟩ := DiagramEq.prop_diagtonf (nameDiag D₂)
  let v : QubitBasis (m + n) → ℝ≥0 := fun w ↦ (nameDiag D₁).interp w 0
  have hv1 : ∀ w z, nf₁.toDiag.interp w z = v w := fun w z ↦ by
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    exact (congrFun (congrFun hnf₁.sound w) 0).symm
  have hv2 : ∀ w z, nf₂.toDiag.interp w z = v w := fun w z ↦ by
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    have h1 := (congrFun (congrFun hnf₂.sound w) 0).symm
    have h2 := congrFun (congrFun hname w) 0
    exact h1.trans h2.symm
  obtain ⟨E, hE⟩ := normalForm_vecSupport_affine nf₁
  have hv_aff : ∃ E : AffineSubspace (ZMod 2) (QubitBasis (m + n)),
      vecSupport v = (E : Set (QubitBasis (m + n))) := by
    refine ⟨E, ?_⟩
    rw [← hE]
    congr 1
    funext w
    exact (hv1 w 0).symm
  have hnf_eq : nf₁ = nf₂ := (prop_uniquenf v hv_aff).unique hv1 hv2
  rw [hnf_eq] at hnf₁
  exact DiagramEq.trans hnf₁ (DiagramEq.symm hnf₂)

/-- Theorem 1 (`thm`, `main.tex:471-473`): the decohered ZX-calculus is sound, universal, and
complete for matrices in `M_{2^m × 2^n}(ℝ≥0)` of affine support. -/
theorem thm_decohered_zx {n m : ℕ} :
    (∀ D : DecZX n m, HasAffineSupport D.interp) ∧
    (∀ M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0,
      HasAffineSupport M → ∃ D : DecZX n m, D.interp = M) ∧
    (∀ D₁ D₂ : DecZX n m, D₁ ≋ D₂ ↔ D₁.interp = D₂.interp) :=
  ⟨fun D ↦ decZX_interp_hasAffineSupport D,
   fun M hM ↦ decZX_universal M hM,
   fun _ _ ↦ ⟨fun h ↦ h.sound, fun h ↦ decZX_complete h⟩⟩

/-! ### Non-representability of the classical AND gate (`main.tex:455-457`) -/

/-- The classical 2-input, 1-output AND gate matrix `|x, y⟩ ↦ |x ∧ y⟩` over `ℝ≥0`. -/
@[expose] def andGateMat : Matrix (QubitBasis 1) (QubitBasis 2) ℝ≥0 :=
  detMatNNReal fun z _ ↦ z 0 * z 1

/-- The classical AND gate does not have affine support (`main.tex:455-457`). -/
theorem not_hasAffineSupport_andGate : ¬ HasAffineSupport andGateMat := by
  intro haff
  obtain ⟨S, hS⟩ := (hasAffineSupport_iff andGateMat).mp haff
  let w₀ : QubitBasis (1 + 2) := (splitBasis 1 2).symm (fun _ ↦ 0, ![0, 0])
  let w₁ : QubitBasis (1 + 2) := (splitBasis 1 2).symm (fun _ ↦ 0, ![1, 0])
  let w₂ : QubitBasis (1 + 2) := (splitBasis 1 2).symm (fun _ ↦ 0, ![0, 1])
  have hw₀ : w₀ ∈ (S : Set (QubitBasis (1 + 2))) := by
    rw [hS, mem_matSupport]
    simp [w₀, andGateMat, detMatNNReal_apply]
  have hw₁ : w₁ ∈ (S : Set (QubitBasis (1 + 2))) := by
    rw [hS, mem_matSupport]
    simp [w₁, andGateMat, detMatNNReal_apply]
  have hw₂ : w₂ ∈ (S : Set (QubitBasis (1 + 2))) := by
    rw [hS, mem_matSupport]
    simp [w₂, andGateMat, detMatNNReal_apply]
  have hw₃ : (w₁ -ᵥ w₀) +ᵥ w₂ ∈ (S : Set (QubitBasis (1 + 2))) :=
    AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hw₁ hw₀) hw₂
  rw [hS, mem_matSupport] at hw₃
  have h0 : splitBasis 1 2 w₀ = (fun _ ↦ 0, ![0, 0]) := Equiv.apply_symm_apply _ _
  have h1 : splitBasis 1 2 w₁ = (fun _ ↦ 0, ![1, 0]) := Equiv.apply_symm_apply _ _
  have h2 : splitBasis 1 2 w₂ = (fun _ ↦ 0, ![0, 1]) := Equiv.apply_symm_apply _ _
  have hval : (w₁ -ᵥ w₀) +ᵥ w₂ = (splitBasis 1 2).symm (fun _ ↦ 0, ![1, 1]) := by
    apply (splitBasis 1 2).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · have hlin : (splitBasis 1 2 ((w₁ -ᵥ w₀) +ᵥ w₂)).1 i =
          (splitBasis 1 2 w₁).1 i - (splitBasis 1 2 w₀).1 i + (splitBasis 1 2 w₂).1 i := by
        simp only [splitBasis_apply_fst, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.sub_apply]
      rw [hlin, h0, h1, h2]
      fin_cases i; decide
    · have hlin : (splitBasis 1 2 ((w₁ -ᵥ w₀) +ᵥ w₂)).2 j =
          (splitBasis 1 2 w₁).2 j - (splitBasis 1 2 w₀).2 j + (splitBasis 1 2 w₂).2 j := by
        simp only [splitBasis_apply_snd, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.sub_apply]
      rw [hlin, h0, h1, h2]
      fin_cases j <;> decide
  rw [hval] at hw₃
  simp only [andGateMat, detMatNNReal_apply, Equiv.apply_symm_apply] at hw₃
  refine hw₃ ?_
  have hne : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠
      (fun _ : Fin 1 ↦ (![(1 : ZMod 2), 1] 0) * (![(1 : ZMod 2), 1] 1)) := by
    intro h; exact absurd (congrFun h 0) (by decide)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- The classical AND gate cannot be represented by any decohered ZX-diagram (`main.tex:455-457`).
-/
theorem andGate_not_representable : ¬ ∃ D : DecZX 2 1, D.interp = andGateMat := by
  rintro ⟨D, hD⟩
  exact not_hasAffineSupport_andGate (hD ▸ decZX_interp_hasAffineSupport D)

/-! ### Non-degenerate joint non-vacuity witness -/

/-- Non-degenerate joint witness on `𝔽₂²`: the affine line `{(0, 1), (1, 0)}` with nontrivial
weights `(3, 15)` is realized by a canonical `NormalForm 2` with `A = ![![1], ![1]]` (injective,
column-reduced echelon form), `x = ![0, 1]` (canonical non-pivot complement), `Λ = 3`, and
`lam = ![5]`. -/
theorem normalForm_nondegenerate_witness :
    ∃ nf : NormalForm 2,
      nf.toDiag.interp ![0, 1] 0 = 3 ∧
      nf.toDiag.interp ![1, 0] 0 = 15 ∧
      nf.toDiag.interp ![0, 0] 0 = 0 ∧
      nf.toDiag.interp ![1, 1] 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of ![![1], ![1]]
  have hA_inj : Function.Injective A.mulVec := by
    intro u v huv
    funext j; have hj : j = 0 := Fin.eq_zero j; subst hj
    simpa [A, Matrix.mulVec, dotProduct] using congrFun huv 0
  have hA_cref : IsColumnReducedEchelon A := by
    rw [isColumnReducedEchelon_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hlt; exact absurd hlt (by omega)
    · intro i c _; have hi : i = 0 := Fin.eq_zero i; subst hi; fin_cases c <;> simp [A]
    · intro i₁ i₂ c hlt; exact absurd hlt (by omega)
  let x : QubitBasis 2 := ![0, 1]
  have hx_comp : IsCanonicalComplement A x := by
    rw [isCanonicalComplement_iff]
    intro j i hlead
    have hj : j = 0 := Fin.eq_zero j; subst hj
    fin_cases i
    · rfl
    · exfalso
      have h0 := hlead.1 (0 : Fin 2) (by decide)
      exact absurd h0 (by decide)
  let nf : NormalForm 2 :=
    .nonzero 1 A hA_inj hA_cref x hx_comp 3 (by norm_num) (fun _ ↦ 5) (fun _ ↦ by norm_num)
  have hfnf0 : (fnf (3 : ℝ≥0) (fun _ : Fin (2 ^ 1 - 1) ↦ (5 : ℝ≥0))).interp (fun _ ↦ 0) 0 = 3 := by
    rw [interp_fnf]
    have hprod : (∏ j : Fin (2 ^ 1 - 1),
        (5 : ℝ≥0) ^ (bitDot (fun _ : Fin 1 ↦ (0 : ZMod 2)) (nonzeroBasisEquiv 1 j).1).val) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hbd : bitDot (fun _ : Fin 1 ↦ (0 : ZMod 2)) (nonzeroBasisEquiv 1 j).1 = 0 := by
        rw [bitDot_one]; simp
      rw [hbd]; simp
    rw [hprod, mul_one]
  have hfnf1 : (fnf (3 : ℝ≥0) (fun _ : Fin (2 ^ 1 - 1) ↦ (5 : ℝ≥0))).interp (fun _ ↦ 1) 0 = 15 := by
    rw [interp_fnf]
    let j0 : Fin (2 ^ 1 - 1) := ⟨0, by decide⟩
    have hprod : (∏ j : Fin (2 ^ 1 - 1),
        (5 : ℝ≥0) ^ (bitDot (fun _ : Fin 1 ↦ (1 : ZMod 2)) (nonzeroBasisEquiv 1 j).1).val) = 5 := by
      rw [Finset.prod_eq_single j0]
      · have hne : (nonzeroBasisEquiv 1 j0).1 ≠ 0 := (nonzeroBasisEquiv 1 j0).2
        have hv : (nonzeroBasisEquiv 1 j0).1 0 = 1 := by
          rcases zmod2_eq_zero_or_one ((nonzeroBasisEquiv 1 j0).1 0) with h | h
          · exfalso; apply hne; funext i; fin_cases i; exact h
          · exact h
        have hbd : bitDot (fun _ : Fin 1 ↦ (1 : ZMod 2)) (nonzeroBasisEquiv 1 j0).1 = 1 := by
          rw [bitDot_one, hv]; exact mul_one 1
        rw [hbd, ZMod.val_one, pow_one]
      · intro j _ hj; exfalso; exact hj (Fin.ext (by omega))
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hprod]; norm_num
  have hA0 : A.mulVec (fun _ ↦ 0) + x = ![0, 1] := by
    funext i; fin_cases i <;> simp [A, x, dotProduct]
  have hA1 : A.mulVec (fun _ ↦ 1) + x = ![1, 0] := by
    funext i; fin_cases i <;> decide
  have hsplit_sum : ∀ w : QubitBasis 2,
      nf.toDiag.interp w 0 =
        (if w = ![0, 1] then (3 : ℝ≥0) else 0) + (if w = ![1, 0] then 15 else 0) := by
    intro w
    rw [interp_normalForm_nonzero]
    have huniv : (Finset.univ : Finset (QubitBasis 1)) =
        {(fun _ ↦ (0 : ZMod 2)), (fun _ ↦ (1 : ZMod 2))} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases zmod2_eq_zero_or_one (y 0) with h | h
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) :=
      fun h ↦ absurd (congrFun h 0) (by decide)
    rw [huniv, Finset.sum_pair h01, hA0, hA1, hfnf0, hfnf1]
  refine ⟨nf, ?_, ?_, ?_, ?_⟩
  · rw [hsplit_sum]; simp [show (![(0 : ZMod 2), 1] ≠ ![1, 0]) by decide]
  · rw [hsplit_sum]; simp [show (![(1 : ZMod 2), 0] ≠ ![0, 1]) by decide]
  · rw [hsplit_sum]
    simp [show (![(0 : ZMod 2), 0] ≠ ![0, 1]) by decide,
      show (![(0 : ZMod 2), 0] ≠ ![1, 0]) by decide]
  · rw [hsplit_sum]
    simp [show (![(1 : ZMod 2), 1] ≠ ![0, 1]) by decide,
      show (![(1 : ZMod 2), 1] ≠ ![1, 0]) by decide]

end DecZX

end Papers.arxiv_2508_04296
