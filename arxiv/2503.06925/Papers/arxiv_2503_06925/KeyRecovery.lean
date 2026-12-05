module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Makwana, Anupama Panigrahi, Saibal K.
   Pal, "Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher
   for Color Image Encryption: Bio-SNOW", arXiv:2503.06925, https://arxiv.org/abs/2503.06925.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2503_06925.OldCipher

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Complete Key Recovery Attack and Rank Analysis on the Al-Husainy et al. Cipher

Formalization of Section 3.3 (`main.tex:201–260`) of Makwana, Panigrahi, and Pal,
*"Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher for Color
Image Encryption: Bio-SNOW"* (`arXiv:2503.06925`), proved under standard Lean axioms:

* **Section 3.3.1 (`main.tex:202–219`, Keysize Reduction Attack)**:
  Diagonal invariance (`encryptBlock_diag`, Eq. (2) at `main.tex:211`), diagonal recovery
  `rv i + cv i = p i i + q i i` (`row_add_col_eq_diag_xor`, Eq. `\eqref{rici}` at
  `main.tex:216`), Block-0 mutator independence (`encryptMulti_zero_indep_mv`), and exact
  single-block keyspace reduction from `2 ^ (3 * N)` to `2 ^ N`
  (`card_rowCol_consistent_with_diag`).
* **Section 3.3.2 (`main.tex:220–222`, Recovering Row and Column Vector)**:
  Inversion of the transposition stage from diagonal bits (`recoverSumMatrix_eq`), exact
  $\mathbb{F}_2$-rank analysis of the reduced off-diagonal system
  (`finrank_range_offDiagReducedMap`, showing rank `N - 1 ≠ N` rather than `N` as stated at
  `main.tex:222`) and the full `N²`-equation system (`finrank_range_fullKeySystemMap`, rank
  `2 * N - 1`), explicit $O(N)$ recovery `recoverRowCol` recovering `(rv, cv)` up to global
  1-bit complement (`recoverRowCol_eq_or_complement`), and proof that exactly `2` pairs
  `(rv, cv)` match a given block (`card_rowCol_consistent_with_block`).
* **Section 3.3.3 (`main.tex:223–260`, Recovering Mutator Vector & Full 2-Block Break)**:
  Exact recovery of `mv` from exact `(rv, cv)` and `(rv', cv')` (`recoverMutatorFromExact_eq`,
  Eq. `\eqref{mveqn}` at `main.tex:254–255`), exact 4-to-1 functional key equivalence `KeyEquiv`
  (`card_keyEquiv`, `keyEquiv_iff_encryptMulti_eq`), counterexample proving literal unique key
  recovery from plaintext-ciphertext pairs is impossible (`not_exact_key_recovery`), and the
  headline **complete functional key recovery and full plaintext extraction theorem** from any
  two consecutive known plaintext-ciphertext blocks (`complete_key_recovery_from_two_blocks` and
  `recoverKey_from_consecutive_blocks`), together with the 4-element candidate set containing the
  exact literal key (`mem_and_card_recoverKeyCandidates`).
* **Formalization note on the `main.tex:141, 207` index typo**: Formal proof
  (`typoEncryptBlock_eq_iff`) that the literal equation `p'_{ij} = p_{ij} ⊕ r_i ⊕ c_i` depends
  only on `r + c`, confirming `p'_{ij} = p_{ij} ⊕ r_i ⊕ c_j` (`main.tex:139, 221, 303`) as the
  intended cipher specification.
-/

public section

namespace Papers.arxiv_2503_06925

/-! ### Helper arithmetic over `ZMod 2` -/

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_add_eq_zero_iff' (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

/-! ### Section 3.3.1: Keysize Reduction Attack (`main.tex:202–219`) -/

/-- Diagonal equation after substitution and transposition (Equation (2), `main.tex:211`):
`q_{ii} = p_{ii} ⊕ r_i ⊕ c_i`. -/
theorem encryptBlock_diag {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (i : Fin N) :
    encryptBlock rv cv p i i = p i i + rv i + cv i := by
  simp [encryptBlock_apply]

/-- Diagonal recovery identity (Equation `\eqref{rici}`, `main.tex:216`):
from a known plaintext-ciphertext diagonal pair `(p_{ii}, q_{ii})`, one recovers
`r_i ⊕ c_i = p_{ii} ⊕ q_{ii}`. -/
theorem row_add_col_eq_diag_xor {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (i : Fin N) :
    rv i + cv i = p i i + encryptBlock rv cv p i i := by
  rw [encryptBlock_diag]
  have hp : p i i + p i i = 0 := zmod2_add_self' (p i i)
  calc
    rv i + cv i = (p i i + p i i) + rv i + cv i := by rw [hp, zero_add]
    _ = p i i + (p i i + rv i + cv i) := by ring

/-- The mutator vector `MV` plays no role in encrypting Block `0`
(Section 3.3.1, `main.tex:203`). -/
theorem encryptMulti_zero_indep_mv {N T : ℕ} [NeZero N] [NeZero T]
    (rv cv mv₁ mv₂ : Fin N → ZMod 2) (P : Fin T → SBlock N) :
    encryptMulti ⟨rv, cv, mv₁⟩ P 0 = encryptMulti ⟨rv, cv, mv₂⟩ P 0 := by
  simp [encryptMulti_apply]

/-- Keysize reduction from `2 ^ (3 * N)` to `2 ^ N` (Section 3.3.1, `main.tex:203, 218`):
once `d = rv + cv` is determined by the `N` diagonal equations `\eqref{rici}`, exactly `2 ^ N`
pairs `(rv, cv)` remain consistent with the diagonal. -/
theorem card_rowCol_consistent_with_diag (N : ℕ) (d : Fin N → ZMod 2) :
    Fintype.card { rc : (Fin N → ZMod 2) × (Fin N → ZMod 2) // rc.1 + rc.2 = d } = 2 ^ N := by
  let e : (Fin N → ZMod 2) ≃ { rc : (Fin N → ZMod 2) × (Fin N → ZMod 2) // rc.1 + rc.2 = d } :=
    { toFun := fun r ↦ ⟨(r, r + d), by
        ext i
        simp only [Pi.add_apply]
        calc
          r i + (r i + d i) = (r i + r i) + d i := by ring
          _ = d i := by rw [zmod2_add_self', zero_add]⟩
      invFun := fun rc ↦ rc.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun rc ↦ by
        apply Subtype.ext
        ext i
        · rfl
        · have h := congrFun rc.property i
          simp only [Pi.add_apply] at h ⊢
          calc
            rc.val.1 i + d i = rc.val.1 i + (rc.val.1 i + rc.val.2 i) := by rw [← h]
            _ = (rc.val.1 i + rc.val.1 i) + rc.val.2 i := by ring
            _ = rc.val.2 i := by rw [zmod2_add_self', zero_add] }
  rw [← Fintype.card_congr e]
  simp [ZMod.card]

/-! ### Section 3.3.2: Recovering Row and Column Vector & Rank Analysis (`main.tex:220–222`) -/

/-- Matrix of recovered sums `A_{ij} = r_i ⊕ c_j` obtained by recovering the transposition mask
`d_k = p_{kk} ⊕ q_{kk}` from the diagonal, undoing Algorithm 1, and XORing with `p`
(Section 3.3.2, `main.tex:221`). -/
def recoverSumMatrix {N : ℕ} (p q : SBlock N) : SBlock N :=
  let d : Fin N → ZMod 2 := fun k ↦ p k k + q k k
  Matrix.of fun i j ↦ p i j + transposeStage d q i j

/-- Entrywise characterization of `recoverSumMatrix`. -/
theorem recoverSumMatrix_apply {N : ℕ} (p q : SBlock N) (i j : Fin N) :
    recoverSumMatrix p q i j = p i j + transposeStage (fun k ↦ p k k + q k k) q i j := by
  rfl

/-- Exact transposition inversion (Section 3.3.2, `main.tex:221`): knowing `d_k = p_{kk} ⊕ q_{kk}`
determines whether `p_{ij} ⊕ r_i ⊕ c_j` equals `q_{ij}` or `q_{ji}`. -/
theorem sub_eq_ciphertext_branch {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (i j : Fin N) :
    let q := encryptBlock rv cv p
    p i j + rv i + cv j = if p i i + q i i ≠ p j j + q j j then q j i else q i j := by
  intro q
  have hd : ∀ k : Fin N, p k k + q k k = rv k + cv k :=
    fun k ↦ (row_add_col_eq_diag_xor rv cv p k).symm
  rw [hd i, hd j]
  by_cases h : rv i + cv i ≠ rv j + cv j
  · simp [q, encryptBlock_apply, h, Ne.symm h]
  · simp [q, encryptBlock_apply, h]

/-- Recovering every pairwise sum `rv i + cv j` from a single known plaintext-ciphertext block
`(p, q)` (Section 3.3.2, `main.tex:221`). -/
theorem recoverSumMatrix_eq {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) (i j : Fin N) :
    recoverSumMatrix p (encryptBlock rv cv p) i j = rv i + cv j := by
  have hd : (fun k : Fin N ↦ p k k + encryptBlock rv cv p k k) = rv + cv := by
    ext k
    exact (row_add_col_eq_diag_xor rv cv p k).symm
  rw [recoverSumMatrix_apply, hd, transposeStage_apply]
  have hsub := sub_eq_ciphertext_branch rv cv p i j
  dsimp only at hsub
  have hdi : p i i + encryptBlock rv cv p i i = rv i + cv i :=
    (row_add_col_eq_diag_xor rv cv p i).symm
  have hdj : p j j + encryptBlock rv cv p j j = rv j + cv j :=
    (row_add_col_eq_diag_xor rv cv p j).symm
  rw [hdi, hdj] at hsub
  have hval :
      (if (rv + cv) i ≠ (rv + cv) j then encryptBlock rv cv p j i else encryptBlock rv cv p i j) =
        p i j + rv i + cv j := by
    simpa [Pi.add_apply] using hsub.symm
  rw [hval]
  have hp : p i j + p i j = 0 := zmod2_add_self' (p i j)
  calc
    p i j + (p i j + rv i + cv j) = (p i j + p i j) + rv i + cv j := by ring
    _ = rv i + cv j := by rw [hp, zero_add]

/-! #### Rank analysis of the linear system (`main.tex:222` formalization note) -/

/-- The reduced linear map of `N² - N` off-diagonal equations `r ↦ (r_i + r_j)_{i ≠ j}` over
`ZMod 2` obtained after substituting `c_j = r_j + d_j` (Section 3.3.2, `main.tex:222`). -/
def offDiagReducedMap (N : ℕ) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] ({ e : Fin N × Fin N // e.1 ≠ e.2 } → ZMod 2) where
  toFun r e := r e.val.1 + r e.val.2
  map_add' r₁ r₂ := by
    ext e
    simp only [Pi.add_apply]
    ring
  map_smul' a r := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The kernel of `offDiagReducedMap N` is the 1-dimensional subspace spanned by the all-ones
vector `1` for every `N ≥ 1`. -/
theorem ker_offDiagReducedMap (N : ℕ) [NeZero N] :
    LinearMap.ker (offDiagReducedMap N) =
      Submodule.span (ZMod 2) {fun _ : Fin N ↦ (1 : ZMod 2)} := by
  ext r
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hr
    refine ⟨r 0, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    by_cases hi : i = 0
    · rw [hi]
    · have h0i := congrFun hr ⟨(0, i), Ne.symm hi⟩
      change r 0 + r i = 0 at h0i
      exact (zmod2_add_eq_zero_iff' (r 0) (r i)).mp h0i
  · rintro ⟨a, rfl⟩
    ext ⟨⟨i, j⟩, _⟩
    change a * 1 + a * 1 = 0
    rw [mul_one]
    exact zmod2_add_self' a

/-- Exact rank of the `N² - N` reduced off-diagonal equations over `ZMod 2`:
`finrank (range (offDiagReducedMap N)) = N - 1` (for all `N ≥ 1`). -/
theorem finrank_range_offDiagReducedMap (N : ℕ) [NeZero N] :
    Module.finrank (ZMod 2) (LinearMap.range (offDiagReducedMap N)) = N - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (fun _ : Fin N ↦ (1 : ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (offDiagReducedMap N)) = 1 := by
    rw [ker_offDiagReducedMap, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (offDiagReducedMap N)
  have hdom : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    simp
  omega

/-- Refutation of the literal statement at `main.tex:222`: the `N² - N` off-diagonal equations
over `ZMod 2` have rank `N - 1`, never `N`, so there do not exist `N` linearly independent
equations determining `rv` uniquely. -/
theorem not_finrank_offDiagReducedMap_eq (N : ℕ) [NeZero N] :
    Module.finrank (ZMod 2) (LinearMap.range (offDiagReducedMap N)) ≠ N := by
  rw [finrank_range_offDiagReducedMap]
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  omega

/-- The full `N²`-equation linear map `(r, c) ↦ (r_i + c_j)_{i, j}` over `ZMod 2` in `2N`
unknowns. -/
def fullKeySystemMap (N : ℕ) :
    ((Fin N → ZMod 2) × (Fin N → ZMod 2)) →ₗ[ZMod 2] (Fin N × Fin N → ZMod 2) where
  toFun rc p := rc.1 p.1 + rc.2 p.2
  map_add' rc₁ rc₂ := by
    ext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a rc := by
    ext p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The kernel of `fullKeySystemMap N` is the 1-dimensional subspace spanned by `(1, 1)`. -/
theorem ker_fullKeySystemMap (N : ℕ) [NeZero N] :
    LinearMap.ker (fullKeySystemMap N) =
      Submodule.span (ZMod 2) {(fun _ : Fin N ↦ (1 : ZMod 2), fun _ : Fin N ↦ (1 : ZMod 2))} := by
  ext ⟨r, c⟩
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hrc
    refine ⟨r 0, ?_⟩
    ext i
    · change r 0 * 1 = r i
      rw [mul_one]
      have h00 := congrFun hrc (0, 0)
      have hi0 := congrFun hrc (i, 0)
      change r 0 + c 0 = 0 at h00
      change r i + c 0 = 0 at hi0
      have hc0 : r 0 = c 0 := (zmod2_add_eq_zero_iff' (r 0) (c 0)).mp h00
      have hri : r i = c 0 := (zmod2_add_eq_zero_iff' (r i) (c 0)).mp hi0
      exact hc0.trans hri.symm
    · change r 0 * 1 = c i
      rw [mul_one]
      have h0i := congrFun hrc (0, i)
      change r 0 + c i = 0 at h0i
      exact (zmod2_add_eq_zero_iff' (r 0) (c i)).mp h0i
  · rintro ⟨a, h⟩
    have hr : r = fun _ ↦ a := by
      have h1 := congrArg Prod.fst h
      ext i
      simpa using (congrFun h1 i).symm
    have hc : c = fun _ ↦ a := by
      have h2 := congrArg Prod.snd h
      ext i
      simpa using (congrFun h2 i).symm
    rw [hr, hc]
    ext ⟨i, j⟩
    change a + a = 0
    exact zmod2_add_self' a

/-- Exact rank of the full `N²`-equation system in `2N` unknowns: `2 * N - 1` (for all `N ≥ 1`). -/
theorem finrank_range_fullKeySystemMap (N : ℕ) [NeZero N] :
    Module.finrank (ZMod 2) (LinearMap.range (fullKeySystemMap N)) = 2 * N - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : ((fun _ : Fin N ↦ (1 : ZMod 2)), (fun _ : Fin N ↦ (1 : ZMod 2))) ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg Prod.fst h) 0
    exact one_ne_zero h0
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (fullKeySystemMap N)) = 1 := by
    rw [ker_fullKeySystemMap, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (fullKeySystemMap N)
  have hdom : Module.finrank (ZMod 2) ((Fin N → ZMod 2) × (Fin N → ZMod 2)) = 2 * N := by
    rw [Module.finrank_prod]
    simp
    omega
  omega

/-! #### Explicit $O(N)$ Single-Block Row/Column Recovery -/

/-- Explicit single-block recovery algorithm (sharp form of Section 3.3.2, `main.tex:220–222`):
from a single known plaintext-ciphertext block `(p, q)`, computes
`r̂_i = A_{i,0} ⊕ A_{0,0}` and `ĉ_j = A_{0,j}` where `A = recoverSumMatrix p q`. -/
def recoverRowCol {N : ℕ} [NeZero N] (p q : SBlock N) :
    (Fin N → ZMod 2) × (Fin N → ZMod 2) :=
  let A := recoverSumMatrix p q
  (fun i ↦ A i 0 + A 0 0, fun j ↦ A 0 j)

/-- Exact closed form of `recoverRowCol`: it recovers `(rv, cv)` shifted by the single unknown
bit `rv 0`. -/
theorem recoverRowCol_encryptBlock {N : ℕ} [NeZero N] (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    recoverRowCol p (encryptBlock rv cv p) =
      (fun i ↦ rv i + rv 0, fun j ↦ cv j + rv 0) := by
  ext i
  · change recoverSumMatrix p (encryptBlock rv cv p) i 0 +
        recoverSumMatrix p (encryptBlock rv cv p) 0 0 = rv i + rv 0
    rw [recoverSumMatrix_eq, recoverSumMatrix_eq]
    calc
      rv i + cv 0 + (rv 0 + cv 0) = rv i + rv 0 + (cv 0 + cv 0) := by ring
      _ = rv i + rv 0 := by rw [zmod2_add_self', add_zero]
  · change recoverSumMatrix p (encryptBlock rv cv p) 0 i = cv i + rv 0
    rw [recoverSumMatrix_eq, add_comm]

/-- `recoverRowCol` recovers either `(rv, cv)` literally or its global bitwise complement
`(rv + 1, cv + 1)`. -/
theorem recoverRowCol_eq_or_complement {N : ℕ} [NeZero N] (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    recoverRowCol p (encryptBlock rv cv p) = (rv, cv) ∨
      recoverRowCol p (encryptBlock rv cv p) = (rv + fun _ ↦ 1, cv + fun _ ↦ 1) := by
  rw [recoverRowCol_encryptBlock]
  rcases zmod2_eq_zero_or_one' (rv 0) with h0 | h1
  · left
    ext i <;> simp [h0]
  · right
    ext i <;> simp [h1]

/-- The sum `r̂ + ĉ` returned by `recoverRowCol` matches `rv + cv` with zero ambiguity. -/
theorem recoverRowCol_sum {N : ℕ} [NeZero N] (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    (recoverRowCol p (encryptBlock rv cv p)).1 + (recoverRowCol p (encryptBlock rv cv p)).2 =
      rv + cv := by
  rw [recoverRowCol_encryptBlock]
  ext i
  simp only [Pi.add_apply]
  calc
    rv i + rv 0 + (cv i + rv 0) = rv i + cv i + (rv 0 + rv 0) := by ring
    _ = rv i + cv i := by rw [zmod2_add_self', add_zero]

/-- Functional equivalence of `recoverRowCol`: the recovered pair `(r̂, ĉ)` encrypts and decrypts
**every** `N × N` block identically to `(rv, cv)`. -/
theorem encryptBlock_recoverRowCol {N : ℕ} [NeZero N] (rv cv : Fin N → ZMod 2) (p p' : SBlock N) :
    let rc := recoverRowCol p (encryptBlock rv cv p)
    encryptBlock rc.1 rc.2 p' = encryptBlock rv cv p' := by
  intro rc
  have hrc : rc = (fun i ↦ rv i + rv 0, fun j ↦ cv j + rv 0) :=
    recoverRowCol_encryptBlock rv cv p
  rw [hrc]
  ext a b
  have hsum : ∀ k : Fin N, (rv k + rv 0) + (cv k + rv 0) = rv k + cv k := by
    intro k
    calc
      rv k + rv 0 + (cv k + rv 0) = rv k + cv k + (rv 0 + rv 0) := by ring
      _ = rv k + cv k := by rw [zmod2_add_self', add_zero]
  have hsub : ∀ i j : Fin N, p' i j + (rv i + rv 0) + (cv j + rv 0) = p' i j + rv i + cv j := by
    intro i j
    calc
      p' i j + (rv i + rv 0) + (cv j + rv 0)
          = p' i j + rv i + cv j + (rv 0 + rv 0) := by ring
      _ = p' i j + rv i + cv j := by rw [zmod2_add_self', add_zero]
  simp only [encryptBlock_apply, hsum, hsub]

/-- Characterization of single-block key collisions: `(r', c')` encrypts a single block `p`
identically to `(r, c)` iff `(r', c') = (r, c)` or `(r', c') = (r + 1, c + 1)`. -/
theorem encryptBlock_eq_iff_eq_or_complement {N : ℕ} [NeZero N]
    (rv₁ cv₁ rv₂ cv₂ : Fin N → ZMod 2) (p : SBlock N) :
    encryptBlock rv₁ cv₁ p = encryptBlock rv₂ cv₂ p ↔
      ∃ a : ZMod 2, rv₂ = rv₁ + (fun _ ↦ a) ∧ cv₂ = cv₁ + (fun _ ↦ a) := by
  constructor
  · intro h
    refine ⟨rv₁ 0 + rv₂ 0, ?_, ?_⟩
    · ext i
      have h1 := recoverRowCol_encryptBlock rv₁ cv₁ p
      have h2 := recoverRowCol_encryptBlock rv₂ cv₂ p
      rw [h] at h1
      have heq : rv₁ i + rv₁ 0 = rv₂ i + rv₂ 0 :=
        congrFun (congrArg Prod.fst (h1.symm.trans h2)) i
      simp only [Pi.add_apply]
      calc
        rv₂ i = (rv₂ i + rv₂ 0) + rv₂ 0 := by rw [add_assoc, zmod2_add_self', add_zero]
        _ = (rv₁ i + rv₁ 0) + rv₂ 0 := by rw [← heq]
        _ = rv₁ i + (rv₁ 0 + rv₂ 0) := by ring
    · ext j
      have h1 := recoverRowCol_encryptBlock rv₁ cv₁ p
      have h2 := recoverRowCol_encryptBlock rv₂ cv₂ p
      rw [h] at h1
      have heq : cv₁ j + rv₁ 0 = cv₂ j + rv₂ 0 :=
        congrFun (congrArg Prod.snd (h1.symm.trans h2)) j
      simp only [Pi.add_apply]
      calc
        cv₂ j = (cv₂ j + rv₂ 0) + rv₂ 0 := by rw [add_assoc, zmod2_add_self', add_zero]
        _ = (cv₁ j + rv₁ 0) + rv₂ 0 := by rw [← heq]
        _ = cv₁ j + (rv₁ 0 + rv₂ 0) := by ring
  · rintro ⟨a, rfl, rfl⟩
    ext i j
    have hsum : ∀ k : Fin N, (rv₁ k + a) + (cv₁ k + a) = rv₁ k + cv₁ k := by
      intro k
      calc
        rv₁ k + a + (cv₁ k + a) = rv₁ k + cv₁ k + (a + a) := by ring
        _ = rv₁ k + cv₁ k := by rw [zmod2_add_self', add_zero]
    have hsub : ∀ x y : Fin N, p x y + (rv₁ x + a) + (cv₁ y + a) = p x y + rv₁ x + cv₁ y := by
      intro x y
      calc
        p x y + (rv₁ x + a) + (cv₁ y + a) = p x y + rv₁ x + cv₁ y + (a + a) := by ring
        _ = p x y + rv₁ x + cv₁ y := by rw [zmod2_add_self', add_zero]
    simp only [encryptBlock_apply, Pi.add_apply, hsum, hsub]

/-- Exactly `2` pairs `(rv', cv')` are consistent with a single known plaintext-ciphertext block
`(p, encryptBlock rv cv p)`. -/
theorem card_rowCol_consistent_with_block {N : ℕ} [NeZero N]
    (rv cv : Fin N → ZMod 2) (p : SBlock N) :
    Fintype.card
      { rc : (Fin N → ZMod 2) × (Fin N → ZMod 2) //
        encryptBlock rc.1 rc.2 p = encryptBlock rv cv p } = 2 := by
  let e : ZMod 2 ≃
      { rc : (Fin N → ZMod 2) × (Fin N → ZMod 2) //
        encryptBlock rc.1 rc.2 p = encryptBlock rv cv p } :=
    { toFun := fun a ↦ ⟨(rv + fun _ ↦ a, cv + fun _ ↦ a),
        ((encryptBlock_eq_iff_eq_or_complement rv cv _ _ p).mpr ⟨a, rfl, rfl⟩).symm⟩
      invFun := fun rc ↦ rc.val.1 0 + rv 0
      left_inv := fun a ↦ by
        simp only [Pi.add_apply]
        calc
          rv 0 + a + rv 0 = a + (rv 0 + rv 0) := by ring
          _ = a := by rw [zmod2_add_self', add_zero]
      right_inv := fun rc ↦ by
        obtain ⟨a, ha1, ha2⟩ :=
          (encryptBlock_eq_iff_eq_or_complement rv cv rc.val.1 rc.val.2 p).mp rc.property.symm
        have ha : rc.val.1 0 + rv 0 = a := by
          rw [ha1]
          simp only [Pi.add_apply]
          calc
            rv 0 + a + rv 0 = a + (rv 0 + rv 0) := by ring
            _ = a := by rw [zmod2_add_self', add_zero]
        apply Subtype.ext
        dsimp only
        rw [ha]
        exact Prod.ext ha1.symm ha2.symm }
  rw [← Fintype.card_congr e, ZMod.card]

/-! ### Section 3.3.3: Mutator Recovery, 4-to-1 Equivalence & Complete 2-Block Break -/

/-- Recovering the mutator vector `mv` from `(rv, cv)` and the next block's row vector `rv'`
via Equation `\eqref{mveqn}` (`main.tex:254`). -/
def recoverMutatorFromExact {N : ℕ} [NeZero N] (rv cv rv' : Fin N → ZMod 2) :
    Fin N → ZMod 2 :=
  rv' + leftCyclicShift (rv + cv)

/-- Equation `\eqref{mveqn}` (`main.tex:254`): when exact `(rv, cv)` and `(rv', cv')` of two
consecutive blocks are known, `rv' + ls = mv`. -/
theorem recoverMutatorFromExact_eq {N : ℕ} [NeZero N] (rv cv mv : Fin N → ZMod 2) :
    recoverMutatorFromExact rv cv (keyUpdateStep mv (rv, cv)).1 = mv := by
  ext i
  simp only [recoverMutatorFromExact, keyUpdateStep_fst, Pi.add_apply]
  calc
    leftCyclicShift (rv + cv) i + mv i + leftCyclicShift (rv + cv) i
        = mv i + (leftCyclicShift (rv + cv) i + leftCyclicShift (rv + cv) i) := by ring
    _ = mv i := by rw [zmod2_add_self', add_zero]

/-- Companion Equation `\eqref{mveqn}` (`main.tex:255`): `cv' + rs = mv` as well. -/
theorem recoverMutatorFromCol_eq {N : ℕ} [NeZero N] (rv cv mv : Fin N → ZMod 2) :
    (keyUpdateStep mv (rv, cv)).2 + rightCyclicShift (rv + cv) = mv := by
  ext i
  simp only [keyUpdateStep_snd, Pi.add_apply]
  calc
    rightCyclicShift (rv + cv) i + mv i + rightCyclicShift (rv + cv) i
        = mv i + (rightCyclicShift (rv + cv) i + rightCyclicShift (rv + cv) i) := by ring
    _ = mv i := by rw [zmod2_add_self', add_zero]

/-- Complementing both `rv` and `cv` of an `OldKey N` (first unobservable 1-bit gauge symmetry). -/
def complementRowCol {N : ℕ} (K : OldKey N) : OldKey N :=
  ⟨K.rv + fun _ ↦ 1, K.cv + fun _ ↦ 1, K.mv⟩

/-- Complementing `mv` of an `OldKey N` (second unobservable 1-bit gauge symmetry). -/
def complementMutator {N : ℕ} (K : OldKey N) : OldKey N :=
  ⟨K.rv, K.cv, K.mv + fun _ ↦ 1⟩

/-- For every `N ≥ 1`, complementing `(rv, cv)` produces a strictly distinct key. -/
theorem complementRowCol_ne_self {N : ℕ} [NeZero N] (K : OldKey N) :
    complementRowCol K ≠ K := by
  intro h
  have h0 := congrFun (congrArg OldKey.rv h) 0
  simp [complementRowCol] at h0

/-- For every `N ≥ 1`, complementing `mv` produces a strictly distinct key. -/
theorem complementMutator_ne_self {N : ℕ} [NeZero N] (K : OldKey N) :
    complementMutator K ≠ K := by
  intro h
  have h0 := congrFun (congrArg OldKey.mv h) 0
  simp [complementMutator] at h0

/-- Functional key equivalence relation on `OldKey N`: two keys differ only by global bitwise
complementation of `(rv, cv)` (bit `a`) and/or global bitwise complementation of `mv` (bit `b`). -/
def KeyEquiv {N : ℕ} (K₁ K₂ : OldKey N) : Prop :=
  ∃ a b : ZMod 2,
    K₂.rv = K₁.rv + (fun _ ↦ a) ∧
    K₂.cv = K₁.cv + (fun _ ↦ a) ∧
    K₂.mv = K₁.mv + (fun _ ↦ b)

/-- Characterization of `KeyEquiv`. -/
theorem keyEquiv_iff {N : ℕ} (K₁ K₂ : OldKey N) :
    KeyEquiv K₁ K₂ ↔
      ∃ a b : ZMod 2,
        K₂.rv = K₁.rv + (fun _ ↦ a) ∧
        K₂.cv = K₁.cv + (fun _ ↦ a) ∧
        K₂.mv = K₁.mv + (fun _ ↦ b) := by
  rfl

instance instDecidableKeyEquiv {N : ℕ} (K₁ K₂ : OldKey N) : Decidable (KeyEquiv K₁ K₂) :=
  decidable_of_iff _ (keyEquiv_iff K₁ K₂).symm

/-- `KeyEquiv` is reflexive. -/
theorem keyEquiv_refl {N : ℕ} (K : OldKey N) : KeyEquiv K K :=
  ⟨0, 0, by ext i; simp, by ext i; simp, by ext i; simp⟩

/-- `KeyEquiv` is symmetric. -/
theorem keyEquiv_symm {N : ℕ} {K₁ K₂ : OldKey N} (h : KeyEquiv K₁ K₂) : KeyEquiv K₂ K₁ := by
  rcases h with ⟨a, b, hrv, hcv, hmv⟩
  refine ⟨a, b, ?_, ?_, ?_⟩
  · ext i; rw [hrv]; simp only [Pi.add_apply, add_assoc, zmod2_add_self', add_zero]
  · ext i; rw [hcv]; simp only [Pi.add_apply, add_assoc, zmod2_add_self', add_zero]
  · ext i; rw [hmv]; simp only [Pi.add_apply, add_assoc, zmod2_add_self', add_zero]

/-- `KeyEquiv` is transitive. -/
theorem keyEquiv_trans {N : ℕ} {K₁ K₂ K₃ : OldKey N}
    (h₁₂ : KeyEquiv K₁ K₂) (h₂₃ : KeyEquiv K₂ K₃) : KeyEquiv K₁ K₃ := by
  rcases h₁₂ with ⟨a₁, b₁, hrv₁, hcv₁, hmv₁⟩
  rcases h₂₃ with ⟨a₂, b₂, hrv₂, hcv₂, hmv₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
  · ext i; rw [hrv₂, hrv₁]; simp only [Pi.add_apply]; ring
  · ext i; rw [hcv₂, hcv₁]; simp only [Pi.add_apply]; ring
  · ext i; rw [hmv₂, hmv₁]; simp only [Pi.add_apply]; ring

/-- Every `KeyEquiv` equivalence class has cardinality exactly `4` (for all `N ≥ 1`). -/
theorem card_keyEquiv {N : ℕ} [NeZero N] (K : OldKey N) :
    Fintype.card { K' : OldKey N // KeyEquiv K K' } = 4 := by
  let e : (ZMod 2 × ZMod 2) ≃ { K' : OldKey N // KeyEquiv K K' } :=
    { toFun := fun ab ↦
        ⟨⟨K.rv + fun _ ↦ ab.1, K.cv + fun _ ↦ ab.1, K.mv + fun _ ↦ ab.2⟩,
          ⟨ab.1, ab.2, rfl, rfl, rfl⟩⟩
      invFun := fun K' ↦ (K'.val.rv 0 + K.rv 0, K'.val.mv 0 + K.mv 0)
      left_inv := fun ⟨a, b⟩ ↦ by
        ext
        · change K.rv 0 + a + K.rv 0 = a
          calc
            K.rv 0 + a + K.rv 0 = a + (K.rv 0 + K.rv 0) := by ring
            _ = a := by rw [zmod2_add_self', add_zero]
        · change K.mv 0 + b + K.mv 0 = b
          calc
            K.mv 0 + b + K.mv 0 = b + (K.mv 0 + K.mv 0) := by ring
            _ = b := by rw [zmod2_add_self', add_zero]
      right_inv := fun K' ↦ by
        rcases K'.property with ⟨a, b, hrv, hcv, hmv⟩
        have ha : K'.val.rv 0 + K.rv 0 = a := by
          rw [hrv]
          simp only [Pi.add_apply]
          calc
            K.rv 0 + a + K.rv 0 = a + (K.rv 0 + K.rv 0) := by ring
            _ = a := by rw [zmod2_add_self', add_zero]
        have hb : K'.val.mv 0 + K.mv 0 = b := by
          rw [hmv]
          simp only [Pi.add_apply]
          calc
            K.mv 0 + b + K.mv 0 = b + (K.mv 0 + K.mv 0) := by ring
            _ = b := by rw [zmod2_add_self', add_zero]
        apply Subtype.ext
        ext i
        · change K.rv i + (K'.val.rv 0 + K.rv 0) = K'.val.rv i
          rw [ha, hrv]; rfl
        · change K.cv i + (K'.val.rv 0 + K.rv 0) = K'.val.cv i
          rw [ha, hcv]; rfl
        · change K.mv i + (K'.val.mv 0 + K.mv 0) = K'.val.mv i
          rw [hb, hmv]; rfl }
  rw [← Fintype.card_congr e]
  simp [ZMod.card]

private lemma roundKey_of_keyEquiv_sum {N : ℕ} [NeZero N] {K₁ K₂ : OldKey N}
    (h : KeyEquiv K₁ K₂) (t : ℕ) :
    (roundKey K₂ t).1 + (roundKey K₂ t).2 = (roundKey K₁ t).1 + (roundKey K₁ t).2 := by
  induction t with
  | zero =>
      rcases h with ⟨a, _, hrv, hcv, _⟩
      ext i
      simp only [roundKey_zero, Pi.add_apply, hrv, hcv]
      calc
        K₁.rv i + a + (K₁.cv i + a) = K₁.rv i + K₁.cv i + (a + a) := by ring
        _ = K₁.rv i + K₁.cv i := by rw [zmod2_add_self', add_zero]
  | succ t ih =>
      rw [roundKey_sum_succ, roundKey_sum_succ, ih]

private lemma roundKey_of_keyEquiv_succ {N : ℕ} [NeZero N] {K₁ K₂ : OldKey N}
    {a b : ZMod 2} (hrv : K₂.rv = K₁.rv + fun _ ↦ a) (hcv : K₂.cv = K₁.cv + fun _ ↦ a)
    (hmv : K₂.mv = K₁.mv + fun _ ↦ b) (t : ℕ) :
    roundKey K₂ (t + 1) =
      ((roundKey K₁ (t + 1)).1 + fun _ ↦ b, (roundKey K₁ (t + 1)).2 + fun _ ↦ b) := by
  have hsum := roundKey_of_keyEquiv_sum ⟨a, b, hrv, hcv, hmv⟩ t
  rw [roundKey_succ, roundKey_succ]
  ext i
  · simp only [keyUpdateStep_fst, Pi.add_apply, hsum, hmv]
    ring
  · simp only [keyUpdateStep_snd, Pi.add_apply, hsum, hmv]
    ring

/-- Functionally equivalent keys produce the **exact same** ciphertext on every plaintext of
every block length `T`. -/
theorem encryptMulti_eq_of_keyEquiv {N T : ℕ} [NeZero N] {K₁ K₂ : OldKey N}
    (h : KeyEquiv K₁ K₂) (P : Fin T → SBlock N) :
    encryptMulti K₁ P = encryptMulti K₂ P := by
  rcases h with ⟨a, b, hrv, hcv, hmv⟩
  ext t i j
  simp only [encryptMulti_apply]
  cases ht : t.val with
  | zero =>
      have h0 : encryptBlock K₁.rv K₁.cv (P t) = encryptBlock K₂.rv K₂.cv (P t) :=
        (encryptBlock_eq_iff_eq_or_complement K₁.rv K₁.cv K₂.rv K₂.cv (P t)).mpr ⟨a, hrv, hcv⟩
      simpa [roundKey_zero] using congrFun (congrFun h0 i) j
  | succ m =>
      have hm := roundKey_of_keyEquiv_succ hrv hcv hmv m
      have hblk :
          encryptBlock (roundKey K₁ (m + 1)).1 (roundKey K₁ (m + 1)).2 (P t) =
            encryptBlock (roundKey K₂ (m + 1)).1 (roundKey K₂ (m + 1)).2 (P t) := by
        rw [hm]
        exact (encryptBlock_eq_iff_eq_or_complement _ _ _ _ (P t)).mpr ⟨b, rfl, rfl⟩
      exact congrFun (congrFun hblk i) j

/-- Complementing `(rv, cv)` leaves multi-block encryption completely unchanged (0% avalanche). -/
theorem encryptMulti_complementRowCol {N T : ℕ} [NeZero N] (K : OldKey N) (P : Fin T → SBlock N) :
    encryptMulti (complementRowCol K) P = encryptMulti K P :=
  (encryptMulti_eq_of_keyEquiv ⟨1, 0, rfl, rfl, by ext i; simp [complementRowCol]⟩ P).symm

/-- Complementing `mv` leaves multi-block encryption completely unchanged (0% avalanche). -/
theorem encryptMulti_complementMutator {N T : ℕ} [NeZero N] (K : OldKey N) (P : Fin T → SBlock N) :
    encryptMulti (complementMutator K) P = encryptMulti K P :=
  (encryptMulti_eq_of_keyEquiv ⟨0, 1, by ext i; simp [complementMutator],
    by ext i; simp [complementMutator], rfl⟩ P).symm

/-- Complementing `(rv, cv)` yields zero avalanche effect on every plaintext. -/
theorem avalancheEffect_complementRowCol {N T : ℕ} [NeZero N] (K : OldKey N)
    (P : Fin T → SBlock N) :
    avalancheEffect (encryptMulti (complementRowCol K) P) (encryptMulti K P) = 0 := by
  rw [encryptMulti_complementRowCol, avalancheEffect_self]

/-- Complementing `mv` yields zero avalanche effect on every plaintext. -/
theorem avalancheEffect_complementMutator {N T : ℕ} [NeZero N] (K : OldKey N)
    (P : Fin T → SBlock N) :
    avalancheEffect (encryptMulti (complementMutator K) P) (encryptMulti K P) = 0 := by
  rw [encryptMulti_complementMutator, avalancheEffect_self]

/-- Agreement on **any single** 2-block plaintext already forces `KeyEquiv K₁ K₂`. -/
theorem keyEquiv_of_encryptMulti_two {N : ℕ} [NeZero N] {K₁ K₂ : OldKey N}
    (P : Fin 2 → SBlock N) (h : encryptMulti K₁ P = encryptMulti K₂ P) :
    KeyEquiv K₁ K₂ := by
  have h0 : encryptBlock K₁.rv K₁.cv (P 0) = encryptBlock K₂.rv K₂.cv (P 0) := by
    simpa [encryptMulti_apply] using congrFun h 0
  obtain ⟨a, hrv, hcv⟩ :=
    (encryptBlock_eq_iff_eq_or_complement K₁.rv K₁.cv K₂.rv K₂.cv (P 0)).mp h0
  have hsum0 : K₂.rv + K₂.cv = K₁.rv + K₁.cv := by
    ext i
    simp only [Pi.add_apply, hrv, hcv]
    calc
      K₁.rv i + a + (K₁.cv i + a) = K₁.rv i + K₁.cv i + (a + a) := by ring
      _ = K₁.rv i + K₁.cv i := by rw [zmod2_add_self', add_zero]
  have h1 :
      encryptBlock (leftCyclicShift (K₁.rv + K₁.cv) + K₁.mv)
        (rightCyclicShift (K₁.rv + K₁.cv) + K₁.mv) (P 1) =
      encryptBlock (leftCyclicShift (K₁.rv + K₁.cv) + K₂.mv)
        (rightCyclicShift (K₁.rv + K₁.cv) + K₂.mv) (P 1) := by
    have h1' := congrFun h 1
    simpa [encryptMulti_apply, keyUpdateStep_fst, keyUpdateStep_snd, hsum0] using h1'
  obtain ⟨b, hmv1, _⟩ :=
    (encryptBlock_eq_iff_eq_or_complement _ _ _ _ (P 1)).mp h1
  have hmv : K₂.mv = K₁.mv + fun _ ↦ b := by
    ext i
    have hi := congrFun hmv1 i
    simp only [Pi.add_apply] at hi ⊢
    calc
      K₂.mv i = leftCyclicShift (K₁.rv + K₁.cv) i +
          (leftCyclicShift (K₁.rv + K₁.cv) i + K₂.mv i) := by
            rw [← add_assoc, zmod2_add_self', zero_add]
      _ = leftCyclicShift (K₁.rv + K₁.cv) i +
          (leftCyclicShift (K₁.rv + K₁.cv) i + K₁.mv i + b) := by rw [hi]
      _ = (leftCyclicShift (K₁.rv + K₁.cv) i + leftCyclicShift (K₁.rv + K₁.cv) i) +
          K₁.mv i + b := by ring
      _ = K₁.mv i + b := by rw [zmod2_add_self', zero_add]
  exact ⟨a, b, hrv, hcv, hmv⟩

/-- Complete characterization of functional key equivalence: two keys encrypt every multi-block
plaintext identically iff they lie in the same 4-element `KeyEquiv` class. -/
theorem keyEquiv_iff_encryptMulti_eq {N : ℕ} [NeZero N] (K₁ K₂ : OldKey N) :
    KeyEquiv K₁ K₂ ↔ ∀ (T : ℕ) (P : Fin T → SBlock N), encryptMulti K₁ P = encryptMulti K₂ P :=
  ⟨fun h _ P ↦ encryptMulti_eq_of_keyEquiv h P,
   fun h ↦ keyEquiv_of_encryptMulti_two (fun _ ↦ 0) (h 2 (fun _ ↦ 0))⟩

/-- Counterexample to literal unique key recovery (`main.tex:222, 259`): because the cipher is
4-to-1 on keys for every `N ≥ 1` and every message length `T`, no algorithm can recover the
exact literal key `K` from `(P, encryptMulti K P)` for all keys `K`. -/
theorem not_exact_key_recovery (N T : ℕ) [NeZero N] :
    ¬ ∃ f : (Fin T → SBlock N) → (Fin T → SBlock N) → OldKey N,
      ∀ (K : OldKey N) (P : Fin T → SBlock N), f P (encryptMulti K P) = K := by
  rintro ⟨f, hf⟩
  let K₀ : OldKey N := ⟨0, 0, 0⟩
  let K₁ : OldKey N := complementRowCol K₀
  let P₀ : Fin T → SBlock N := fun _ ↦ 0
  have henc : encryptMulti K₁ P₀ = encryptMulti K₀ P₀ :=
    encryptMulti_complementRowCol K₀ P₀
  have hEq : K₁ = K₀ := by
    calc
      K₁ = f P₀ (encryptMulti K₁ P₀) := (hf K₁ P₀).symm
      _ = f P₀ (encryptMulti K₀ P₀) := by rw [henc]
      _ = K₀ := hf K₀ P₀
  have h0 : K₁.rv 0 = K₀.rv 0 := congrFun (congrArg OldKey.rv hEq) 0
  simp only [K₁, K₀, complementRowCol, Pi.zero_apply, zero_add] at h0
  exact one_ne_zero h0

/-- Complete 2-block key recovery algorithm (Section 3.3, `main.tex:201–260`): given two
consecutive known plaintext-ciphertext blocks `(p₀, q₀)` and `(p₁, q₁)`, recovers a functionally
equivalent key `K̂ = (r̂₀, ĉ₀, m̂v)` in `O(N)` scalar XOR operations. -/
def recoverKey {N : ℕ} [NeZero N] (p₀ q₀ p₁ q₁ : SBlock N) : OldKey N :=
  let rc₀ := recoverRowCol p₀ q₀
  let rc₁ := recoverRowCol p₁ q₁
  ⟨rc₀.1, rc₀.2, recoverMutatorFromExact rc₀.1 rc₀.2 rc₁.1⟩

/-- The `rv` component of `recoverKey` is `(recoverRowCol p₀ q₀).1`. -/
theorem recoverKey_rv {N : ℕ} [NeZero N] (p₀ q₀ p₁ q₁ : SBlock N) :
    (recoverKey p₀ q₀ p₁ q₁).rv = (recoverRowCol p₀ q₀).1 := by
  rfl

/-- The exact 4-element candidate key set containing the literal secret key `K`, obtained by
enumerating the two 1-bit complement symmetries around `recoverKey p₀ q₀ p₁ q₁`. -/
def recoverKeyCandidates {N : ℕ} [NeZero N] (p₀ q₀ p₁ q₁ : SBlock N) : Finset (OldKey N) :=
  let K := recoverKey p₀ q₀ p₁ q₁
  {K, complementRowCol K, complementMutator K, complementRowCol (complementMutator K)}

/-- `recoverKey` always returns a key in the 4-element functional equivalence class `KeyEquiv`
of the secret key `K`. -/
theorem keyEquiv_recoverKey {N : ℕ} [NeZero N] (K : OldKey N) (P : Fin 2 → SBlock N) :
    KeyEquiv K (recoverKey (P 0) (encryptMulti K P 0) (P 1) (encryptMulti K P 1)) := by
  have hrc0 :
      recoverRowCol (P 0) (encryptMulti K P 0) =
        (fun i ↦ K.rv i + K.rv 0, fun j ↦ K.cv j + K.rv 0) := by
    simpa [encryptMulti_apply] using recoverRowCol_encryptBlock K.rv K.cv (P 0)
  have hsum0 :
      (recoverRowCol (P 0) (encryptMulti K P 0)).1 +
        (recoverRowCol (P 0) (encryptMulti K P 0)).2 = K.rv + K.cv := by
    simpa [encryptMulti_apply] using recoverRowCol_sum K.rv K.cv (P 0)
  have hrc1 :
      recoverRowCol (P 1) (encryptMulti K P 1) =
        (fun i ↦ (roundKey K 1).1 i + (roundKey K 1).1 0,
         fun j ↦ (roundKey K 1).2 j + (roundKey K 1).1 0) := by
    simpa [encryptMulti_apply] using
      recoverRowCol_encryptBlock (roundKey K 1).1 (roundKey K 1).2 (P 1)
  refine ⟨K.rv 0, (roundKey K 1).1 0, ?_, ?_, ?_⟩
  · ext i
    change (recoverRowCol (P 0) (encryptMulti K P 0)).1 i = K.rv i + K.rv 0
    rw [hrc0]
  · ext j
    change (recoverRowCol (P 0) (encryptMulti K P 0)).2 j = K.cv j + K.rv 0
    rw [hrc0]
  · ext i
    change recoverMutatorFromExact
      (recoverRowCol (P 0) (encryptMulti K P 0)).1
      (recoverRowCol (P 0) (encryptMulti K P 0)).2
      (recoverRowCol (P 1) (encryptMulti K P 1)).1 i = K.mv i + (roundKey K 1).1 0
    rw [recoverMutatorFromExact, Pi.add_apply, hsum0, hrc1]
    change (roundKey K 1).1 i + (roundKey K 1).1 0 + leftCyclicShift (K.rv + K.cv) i =
      K.mv i + (roundKey K 1).1 0
    have h1i : (roundKey K 1).1 i = leftCyclicShift (K.rv + K.cv) i + K.mv i := by
      simp [keyUpdateStep_fst]
    rw [h1i]
    calc
      leftCyclicShift (K.rv + K.cv) i + K.mv i + (roundKey K 1).1 0 +
          leftCyclicShift (K.rv + K.cv) i
          = K.mv i + (roundKey K 1).1 0 +
              (leftCyclicShift (K.rv + K.cv) i + leftCyclicShift (K.rv + K.cv) i) := by ring
      _ = K.mv i + (roundKey K 1).1 0 := by rw [zmod2_add_self', add_zero]

/-- The literal secret key `K` always belongs to the 4-element candidate set
`recoverKeyCandidates`, which has cardinality exactly `4`. -/
theorem mem_and_card_recoverKeyCandidates {N : ℕ} [NeZero N] (K : OldKey N)
    (P : Fin 2 → SBlock N) :
    K ∈ recoverKeyCandidates (P 0) (encryptMulti K P 0) (P 1) (encryptMulti K P 1) ∧
    (recoverKeyCandidates (P 0) (encryptMulti K P 0) (P 1) (encryptMulti K P 1)).card = 4 := by
  set K' := recoverKey (P 0) (encryptMulti K P 0) (P 1) (encryptMulti K P 1)
  have heq : KeyEquiv K' K := keyEquiv_symm (keyEquiv_recoverKey K P)
  change K ∈ ({K', complementRowCol K', complementMutator K',
      complementRowCol (complementMutator K')} : Finset (OldKey N)) ∧
    ({K', complementRowCol K', complementMutator K',
      complementRowCol (complementMutator K')} : Finset (OldKey N)).card = 4
  constructor
  · rcases heq with ⟨a, b, hrv, hcv, hmv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one' b with rfl | rfl
    · left; ext i <;> simp [hrv, hcv, hmv]
    · right; right; left; ext i <;> simp [complementMutator, hrv, hcv, hmv]
    · right; left; ext i <;> simp [complementRowCol, hrv, hcv, hmv]
    · right; right; right; ext i <;> simp [complementRowCol, complementMutator, hrv, hcv, hmv]
  · have hne01 : K' ≠ complementRowCol K' := by
      intro h
      have h0 := congrFun (congrArg OldKey.rv h) 0
      simp [complementRowCol] at h0
    have hne02 : K' ≠ complementMutator K' := by
      intro h
      have h0 := congrFun (congrArg OldKey.mv h) 0
      simp [complementMutator] at h0
    have hne03 : K' ≠ complementRowCol (complementMutator K') := by
      intro h
      have h0 := congrFun (congrArg OldKey.rv h) 0
      simp [complementRowCol, complementMutator] at h0
    have hne12 : complementRowCol K' ≠ complementMutator K' := by
      intro h
      have h0 := congrFun (congrArg OldKey.rv h) 0
      simp [complementRowCol, complementMutator] at h0
    have hne13 : complementRowCol K' ≠ complementRowCol (complementMutator K') := by
      intro h
      have h0 := congrFun (congrArg OldKey.mv h) 0
      simp [complementRowCol, complementMutator] at h0
    have hne23 : complementMutator K' ≠ complementRowCol (complementMutator K') := by
      intro h
      have h0 := congrFun (congrArg OldKey.rv h) 0
      simp [complementRowCol, complementMutator] at h0
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]

/-- **Headline Theorem — Complete Key Recovery and Full Plaintext Extraction from 2 Blocks**
(Section 3.3, `main.tex:201–260`): from any two known consecutive plaintext-ciphertext blocks
`(P 0, Q 0)` and `(P 1, Q 1)` encrypted under an unknown key `K : OldKey N`, `recoverKey`
produces a functionally equivalent key `K̂` that encrypts and decrypts **every** message `M` of
**every** block length `T` identically to `K`. -/
theorem complete_key_recovery_from_two_blocks {N : ℕ} [NeZero N]
    (K : OldKey N) (P : Fin 2 → SBlock N) :
    let Q := encryptMulti K P
    let K' := recoverKey (P 0) (Q 0) (P 1) (Q 1)
    KeyEquiv K K' ∧
    (∀ (T : ℕ) (M : Fin T → SBlock N), encryptMulti K' M = encryptMulti K M) ∧
    (∀ (T : ℕ) (M : Fin T → SBlock N), decryptMulti K' (encryptMulti K M) = M) := by
  intro Q K'
  have heq : KeyEquiv K K' := keyEquiv_recoverKey K P
  have henc : ∀ (T : ℕ) (M : Fin T → SBlock N), encryptMulti K' M = encryptMulti K M :=
    fun T M ↦ (encryptMulti_eq_of_keyEquiv heq M).symm
  refine ⟨heq, henc, fun T M ↦ ?_⟩
  rw [← henc T M, decryptMulti_encryptMulti]

/-- Generalized recovery from any two consecutive blocks `t` and `t + 1`: recovers a key `K_t`
that decrypts every subsequent block `t + k` (`k ≥ 0`) identically to `K`. -/
theorem recoverKey_from_consecutive_blocks {N T : ℕ} [NeZero N]
    (K : OldKey N) (P : Fin T → SBlock N) (t : ℕ) (ht : t + 1 < T) :
    let Q := encryptMulti K P
    let K_t := recoverKey (P ⟨t, by omega⟩) (Q ⟨t, by omega⟩)
      (P ⟨t + 1, ht⟩) (Q ⟨t + 1, ht⟩)
    ∀ (k : ℕ) (hk : t + k < T),
      decryptBlock (roundKey K_t k).1 (roundKey K_t k).2 (Q ⟨t + k, hk⟩) = P ⟨t + k, hk⟩ := by
  intro Q K_t k hk
  let K_shift : OldKey N := ⟨(roundKey K t).1, (roundKey K t).2, K.mv⟩
  have hshift : ∀ m : ℕ, roundKey K_shift m = roundKey K (t + m) := by
    intro m
    induction m with
    | zero =>
        simp [K_shift]
    | succ m ihm =>
        have hstep : t + (m + 1) = (t + m) + 1 := by omega
        rw [roundKey_succ, hstep, roundKey_succ, ihm]
  let P₂ : Fin 2 → SBlock N := fun j ↦ P ⟨t + j.val, by omega⟩
  have hQ0 : Q ⟨t, by omega⟩ = encryptMulti K_shift P₂ 0 := by
    simp [Q, P₂, encryptMulti_apply, hshift 0]
  have hQ1 : Q ⟨t + 1, ht⟩ = encryptMulti K_shift P₂ 1 := by
    have hs1 : roundKey K_shift 1 = roundKey K (t + 1) := hshift 1
    simp only [Q, P₂, encryptMulti_apply, Fin.val_one, hs1]
  have hKt : K_t = recoverKey (P₂ 0) (encryptMulti K_shift P₂ 0)
      (P₂ 1) (encryptMulti K_shift P₂ 1) := by
    simp [K_t, P₂, hQ0, hQ1]
  have heq : KeyEquiv K_shift K_t := by
    rw [hKt]
    exact keyEquiv_recoverKey K_shift P₂
  let M : Fin (k + 1) → SBlock N := fun j ↦ P ⟨t + j.val, by omega⟩
  have henc := encryptMulti_eq_of_keyEquiv heq M
  have hlast := congrFun henc ⟨k, Nat.lt_succ_self k⟩
  have hQk : Q ⟨t + k, hk⟩ = encryptBlock (roundKey K_t k).1 (roundKey K_t k).2
      (P ⟨t + k, hk⟩) := by
    simpa [Q, M, encryptMulti_apply, hshift k] using hlast
  rw [hQk, decryptBlock_encryptBlock]

/-! ### Formalization Note on the `main.tex:141, 207` Substitution-Index Typo -/

/-- Literal substitution formula printed at `main.tex:141` and `main.tex:207`:
`p'_{ij} = p_{ij} ⊕ r_i ⊕ c_i` (with index `c_i` instead of `c_j`). -/
def typoSubstituteBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) : SBlock N :=
  Matrix.of fun i j ↦ p i j + rv i + cv i

/-- Single-block encryption using the literal `main.tex:141, 207` formula `p_{ij} ⊕ r_i ⊕ c_i`. -/
def typoEncryptBlock {N : ℕ} (rv cv : Fin N → ZMod 2) (p : SBlock N) : SBlock N :=
  transposeStage (rv + cv) (typoSubstituteBlock rv cv p)

/-- Under the literal `main.tex:141, 207` typo `p_{ij} ⊕ r_i ⊕ c_i`, single-block encryption
depends **solely** on the sum `rv + cv` (leaving all `2 ^ N` pairs with the same sum
indistinguishable), confirming that `p_{ij} ⊕ r_i ⊕ c_j` (`main.tex:139, 221, 303`) is the
intended cipher specification. -/
theorem typoEncryptBlock_eq_iff {N : ℕ} (rv₁ cv₁ rv₂ cv₂ : Fin N → ZMod 2) :
    typoEncryptBlock rv₁ cv₁ = typoEncryptBlock rv₂ cv₂ ↔ rv₁ + cv₁ = rv₂ + cv₂ := by
  constructor
  · intro h
    ext i
    have hi := congrFun (congrFun (congrFun h 0) i) i
    simp only [typoEncryptBlock, transposeStage_diag, typoSubstituteBlock, Matrix.of_apply,
      Matrix.zero_apply, zero_add] at hi
    exact hi
  · intro h
    funext p
    ext a b
    have hsum : ∀ k : Fin N, rv₁ k + cv₁ k = rv₂ k + cv₂ k := fun k ↦ congrFun h k
    simp only [typoEncryptBlock, transposeStage_apply, typoSubstituteBlock, Matrix.of_apply, h,
      add_assoc, hsum]

end Papers.arxiv_2503_06925
