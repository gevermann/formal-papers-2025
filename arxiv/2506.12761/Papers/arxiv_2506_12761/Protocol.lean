module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Taeho Kim, Ji Won Yoon,
   "Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic
   Encryption over the Torus", arXiv:2506.12761, https://arxiv.org/abs/2506.12761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12761.CoreAlgs

import Mathlib.Tactic.NormNum

/-!
# Supporting Algorithms and End-to-End Correctness of VeLoPIR

This module formalizes Sections 4.1, 4.3, 4.4, and 6.1 (`main.tex:280-291, 339-358, 408-458`) of
Joon Soo Yoo, Taeho Kim, and Ji Won Yoon, *Versatile and Fast Location-Based Private Information
Retrieval with Fully Homomorphic Encryption over the Torus* (`arXiv:2506.12761`).

## Main definitions

- `Papers.arxiv_2506_12761.homBitwiseAND`: zero-out function multiplying an encrypted bit `v`
  bitwise against an encrypted `l_S`-bit service vector (`main.tex:340-345, 408-415`).
- `Papers.arxiv_2506_12761.homSum` and `homSumOpt`: sequential and log-depth parallel pairwise
  `HomXOR` aggregation across `M` encrypted service entries (`main.tex:347-352, 448-458`).
- `Papers.arxiv_2506_12761.PairwiseDisjoint`: database non-intersection hypothesis
  (`main.tex:348`).
- `Papers.arxiv_2506_12761.veLoPIREval`, `veLoPIREvalOpt`, `veLoPIRIntV`, `veLoPIRIntVOpt`,
  `veLoPIRCoV`, `veLoPIRCoVOpt`, `veLoPIRIdM`, `veLoPIRIdMOpt`: full VeLoPIR evaluation protocol
  across all three operational modes (`main.tex:280-291, 354-356, 434-458`).

## Main results

- `Papers.arxiv_2506_12761.lem_homBitwiseAND_correct` (`lem:bitAND`, `main.tex:344`):
  preserves `S_i` when `v = 1` and zeroes it out when `v = 0`.
- `Papers.arxiv_2506_12761.lem_homSum_correct` and `lem_homSumOpt_correct` (`lem:HomSum`,
  `main.tex:351`): recovers `S_κ` when at most entry `κ` is nonzero, with parallel depth
  `Nat.clog 2 M`.
- `Papers.arxiv_2506_12761.thm_veLoPIR_correct` (`thm:VeLoPIR`, `main.tex:356`), together with
  `thm_veLoPIR_intV_correct`, `thm_veLoPIR_coV_correct`, and `thm_veLoPIR_idM_correct`:
  end-to-end correctness of VeLoPIR (both standard and parallel-optimized) for all three modes.
- `Papers.arxiv_2506_12761.veLoPIR_nonvacuity_witness`: concrete non-degenerate 3-entry witness
  jointly inhabiting all hypotheses across `IntV`, `CoV`, and `IdM`.
-/

public section

namespace Papers.arxiv_2506_12761

/-! ### 1. Zero-Out Function (`HomBitwiseAND`) -/

/-- `HomBitwiseAND` (`Algorithm~\ref{alg:HomBitwiseAND}`, `main.tex:340-345, 408-415`): applies
`HomAND(v, ct[j], evk)` bitwise across all `lS` bits of an encrypted service entry. -/
noncomputable def homBitwiseAND {n lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (v : TLWECiphertext n) (ct : TLWEWord n lS) : TLWEWord n lS :=
  fun j ↦ homAND bs v (ct j)

/-- **Lemma (`lem:bitAND`, `main.tex:344`)**:
Correctness of `HomBitwiseAND`: if `v` encrypts `true` then `S` is preserved; if `v` encrypts
`false` then all `lS` bits are zeroed out to `0`. -/
theorem lem_homBitwiseAND_correct {n lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {v : TLWECiphertext n} {b : Bool} {ct : TLWEWord n lS} {S : BitVec lS}
    (hv : IsValidTLWE s (1 / 16) v b) (hS : IsValidTLWEWord s (1 / 16) ct S) :
    IsValidTLWEWord s (1 / 16) (homBitwiseAND bs v ct) (if b then S else 0) := by
  refine isValidTLWEWord_of_bits fun j ↦ ?_
  have hand := homAND_valid hbs hv (hS.bit j)
  cases b
  · simpa [homBitwiseAND] using hand
  · simpa [homBitwiseAND] using hand

/-- Positive branch of `lem:bitAND`: `v = Enc(1)` leaves `S` unchanged. -/
theorem lem_homBitwiseAND_true {n lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {v : TLWECiphertext n} {ct : TLWEWord n lS} {S : BitVec lS}
    (hv : IsValidTLWE s (1 / 16) v true) (hS : IsValidTLWEWord s (1 / 16) ct S) :
    IsValidTLWEWord s (1 / 16) (homBitwiseAND bs v ct) S := by
  simpa using lem_homBitwiseAND_correct hbs hv hS

/-- Negative branch of `lem:bitAND`: `v = Enc(0)` zeroes out `S` to `0`. -/
theorem lem_homBitwiseAND_false {n lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {v : TLWECiphertext n} {ct : TLWEWord n lS} {S : BitVec lS}
    (hv : IsValidTLWE s (1 / 16) v false) (hS : IsValidTLWEWord s (1 / 16) ct S) :
    IsValidTLWEWord s (1 / 16) (homBitwiseAND bs v ct) 0 := by
  simpa using lem_homBitwiseAND_correct hbs hv hS

/-! ### 2. Aggregation (`HomSum` and Parallel Reduction `HomSumOPT`) -/

/-- Sequential `HomSum` (`Algorithm~\ref{alg:HomSum}`, `main.tex:347-352`): aggregates `M`
encrypted `lS`-bit service vectors by bitwise `HomXOR`. -/
noncomputable def homSum {n M lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (words : Fin M → TLWEWord n lS) : TLWEWord n lS :=
  fun j ↦ (List.ofFn fun i : Fin M ↦ words i j).foldr (homXOR bs) (tlweTrivial false)

/-- Outermost parallel-optimized `HomSumOPT` (`main.tex:448-458`): aggregates `M` encrypted
`lS`-bit service vectors via bitwise pairwise `HomXOR` binary-tree reduction of depth
`Nat.clog 2 M`. -/
noncomputable def homSumOpt {n M lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (words : Fin M → TLWEWord n lS) : TLWEWord n lS :=
  fun j ↦ treeReduce (homXOR bs) (tlweTrivial false) (List.ofFn fun i : Fin M ↦ words i j)

private lemma forall₂_ofFn' {α β : Type*} {R : α → β → Prop} :
    ∀ {m : ℕ} {f : Fin m → α} {g : Fin m → β},
      (∀ i : Fin m, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | _ + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (forall₂_ofFn' fun i ↦ h i.succ)

private lemma foldr_homXOR_valid {n : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs) :
    ∀ {cts : List (TLWECiphertext n)} {bits : List Bool},
      List.Forall₂ (IsValidTLWE s (1 / 16)) cts bits →
        IsValidTLWE s (1 / 16) (cts.foldr (homXOR bs) (tlweTrivial false))
          (bits.foldr xor false)
  | [], [], .nil => isValidTLWE_trivial s false (by norm_num)
  | _ :: _, _ :: _, .cons h hrest =>
    homXOR_valid hbs h (foldr_homXOR_valid hbs hrest)

private lemma foldr_xor_ofFn_all_false :
    ∀ {M : ℕ} (f : Fin M → Bool),
      (∀ i : Fin M, f i = false) → (List.ofFn f).foldr xor false = false
  | 0, _, _ => rfl
  | _ + 1, f, hall => by
    rw [List.ofFn_succ, List.foldr_cons, hall 0,
      foldr_xor_ofFn_all_false (fun i ↦ f i.succ) (fun i ↦ hall i.succ)]
    rfl

private lemma foldr_xor_ofFn_unique :
    ∀ {M : ℕ} (f : Fin M → Bool) (κ : Fin M),
      (∀ i : Fin M, i ≠ κ → f i = false) → (List.ofFn f).foldr xor false = f κ
  | 0, _, κ, _ => Fin.elim0 κ
  | _ + 1, f, κ, huniq => by
    rw [List.ofFn_succ, List.foldr_cons]
    revert huniq
    refine Fin.cases ?_ ?_ κ
    · intro huniq
      have hrest : (List.ofFn fun i ↦ f i.succ).foldr xor false = false :=
        foldr_xor_ofFn_all_false _ fun i ↦ huniq i.succ (Fin.succ_ne_zero i)
      rw [hrest, Bool.xor_false]
    · intro κ' huniq
      have h0 : f 0 = false := huniq 0 (Fin.succ_ne_zero κ').symm
      have hrec := foldr_xor_ofFn_unique (fun i ↦ f i.succ) κ' fun i hi ↦
        huniq i.succ (fun h ↦ hi (Fin.succ_injective _ h))
      rw [h0, hrec, Bool.false_xor]

private lemma homSum_bit_valid {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i)) (j : Fin lS) :
    IsValidTLWE s (1 / 16) (homSum bs words j)
      ((List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false) :=
  foldr_homXOR_valid hbs (forall₂_ofFn' fun i ↦ (hw i).bit j)

private lemma homSumOpt_bit_valid {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i)) (j : Fin lS) :
    IsValidTLWE s (1 / 16) (homSumOpt bs words j)
      ((List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false) :=
  treeReduce_valid (s := s) (op := homXOR bs) (f := xor) (idBit := false)
    (fun a b c ↦ Bool.xor_assoc a b c) (fun a ↦ Bool.xor_false a)
    (fun _ _ _ _ ha hb ↦ homXOR_valid hbs ha hb)
    (forall₂_ofFn' fun i ↦ (hw i).bit j)

/-- **Lemma (`lem:HomSum`, `main.tex:351`)**:
When all entries except index `κ` are zero, sequential `HomSum` produces a `(1/16)`-valid TLWE
encryption of `plain κ`. -/
theorem lem_homSum_correct {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i))
    (κ : Fin M) (hzero : ∀ i : Fin M, i ≠ κ → plain i = 0) :
    IsValidTLWEWord s (1 / 16) (homSum bs words) (plain κ) :=
  isValidTLWEWord_of_bits fun j ↦ by
    have hbit : (List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false =
        (plain κ).getLsbD j.val :=
      foldr_xor_ofFn_unique _ κ fun i hi ↦ by simp [hzero i hi]
    rw [← hbit]
    exact homSum_bit_valid hbs hw j

/-- All-zero case of `HomSum`: when every entry is zero, `HomSum` encrypts `0`. -/
theorem homSum_zero {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i))
    (hzero : ∀ i : Fin M, plain i = 0) :
    IsValidTLWEWord s (1 / 16) (homSum bs words) 0 :=
  isValidTLWEWord_of_bits fun j ↦ by
    have hbit : (List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false = false :=
      foldr_xor_ofFn_all_false _ fun i ↦ by simp [hzero i]
    have hres := homSum_bit_valid hbs hw j
    rw [hbit] at hres
    simpa using hres

/-- Correctness of parallel-optimized `HomSumOPT` (`main.tex:448-458`): recovers `plain κ` when
all other entries are zero. -/
theorem lem_homSumOpt_correct {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i))
    (κ : Fin M) (hzero : ∀ i : Fin M, i ≠ κ → plain i = 0) :
    IsValidTLWEWord s (1 / 16) (homSumOpt bs words) (plain κ) :=
  isValidTLWEWord_of_bits fun j ↦ by
    have hbit : (List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false =
        (plain κ).getLsbD j.val :=
      foldr_xor_ofFn_unique _ κ fun i hi ↦ by simp [hzero i hi]
    rw [← hbit]
    exact homSumOpt_bit_valid hbs hw j

/-- All-zero case of `HomSumOPT`: when every entry is zero, `HomSumOPT` encrypts `0`. -/
theorem homSumOpt_zero {n M lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {words : Fin M → TLWEWord n lS} {plain : Fin M → BitVec lS}
    (hw : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (words i) (plain i))
    (hzero : ∀ i : Fin M, plain i = 0) :
    IsValidTLWEWord s (1 / 16) (homSumOpt bs words) 0 :=
  isValidTLWEWord_of_bits fun j ↦ by
    have hbit : (List.ofFn fun i : Fin M ↦ (plain i).getLsbD j.val).foldr xor false = false :=
      foldr_xor_ofFn_all_false _ fun i ↦ by simp [hzero i]
    have hres := homSumOpt_bit_valid hbs hw j
    rw [hbit] at hres
    simpa using hres

/-- Parallel reduction depth of `HomSumOPT` across `M` records is `Nat.clog 2 M`
(`main.tex:449-457`). -/
theorem homSumOpt_depth (M : ℕ) :
    treeReduceDepth (List.ofFn fun _ : Fin M ↦ ()).length = Nat.clog 2 M := by
  simp [treeReduceDepth_eq_clog]

/-! ### 3. End-to-End VeLoPIR Protocol (`Algorithm~\ref{alg:VeLoPIR}`) -/

/-- Pairwise disjointness of database locations (`main.tex:348`): no client query matches two
distinct entries `i ≠ j`. -/
def PairwiseDisjoint {M : ℕ} {Loc Query : Type*} (matchesPred : Loc → Query → Prop)
    (locs : Fin M → Loc) : Prop :=
  ∀ i j : Fin M, ∀ q : Query, matchesPred (locs i) q → matchesPred (locs j) q → i = j

/-- Generic `VeLoPIR` evaluation (`Algorithm~\ref{alg:VeLoPIR}`, `main.tex:280-291`): validates
each record `i` via `validate`, zeroes out unrelated services via `HomBitwiseAND`, and aggregates
the masked service entries via `HomSum`. -/
noncomputable def veLoPIREval {n M lS : ℕ} {EncLoc EncQuery : Type*}
    (bs : TLWECiphertext n → TLWECiphertext n)
    (validate : EncLoc → EncQuery → TLWECiphertext n)
    (encLocs : Fin M → EncLoc) (encServices : Fin M → TLWEWord n lS)
    (encQuery : EncQuery) : TLWEWord n lS :=
  homSum bs fun i ↦ homBitwiseAND bs (validate (encLocs i) encQuery) (encServices i)

/-- Outermost parallel-optimized `VeLoPIR` evaluation (`main.tex:434-458`): uses `HomSumOPT`
for log-depth pairwise aggregation. -/
noncomputable def veLoPIREvalOpt {n M lS : ℕ} {EncLoc EncQuery : Type*}
    (bs : TLWECiphertext n → TLWECiphertext n)
    (validate : EncLoc → EncQuery → TLWECiphertext n)
    (encLocs : Fin M → EncLoc) (encServices : Fin M → TLWEWord n lS)
    (encQuery : EncQuery) : TLWEWord n lS :=
  homSumOpt bs fun i ↦ homBitwiseAND bs (validate (encLocs i) encQuery) (encServices i)

private lemma maskedEntry_valid {n M lS : ℕ} {Loc Query EncLoc EncQuery : Type*}
    {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {matchesPred : Loc → Query → Prop} [∀ loc q, Decidable (matchesPred loc q)]
    {validate : EncLoc → EncQuery → TLWECiphertext n}
    {locs : Fin M → Loc} {services : Fin M → BitVec lS} {query : Query}
    {encLocs : Fin M → EncLoc} {encServices : Fin M → TLWEWord n lS} {encQuery : EncQuery}
    (hval : ∀ i : Fin M, IsValidTLWE s (1 / 16) (validate (encLocs i) encQuery)
      (decide (matchesPred (locs i) query)))
    (hserv : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (encServices i) (services i)) (i : Fin M) :
    IsValidTLWEWord s (1 / 16)
      (homBitwiseAND bs (validate (encLocs i) encQuery) (encServices i))
      (if decide (matchesPred (locs i) query) then services i else 0) :=
  lem_homBitwiseAND_correct hbs (hval i) (hserv i)

/-- **Theorem (`thm:VeLoPIR`, `main.tex:354-356`) — Master Correctness**:
Under pairwise disjoint database locations, if the client query matches entry `κ`, then `VeLoPIR`
outputs a `(1/16)`-valid TLWE encryption of `services κ` (so decryption recovers `services κ`). -/
theorem thm_veLoPIR_correct {n M lS : ℕ} {Loc Query EncLoc EncQuery : Type*}
    {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {matchesPred : Loc → Query → Prop} [∀ loc q, Decidable (matchesPred loc q)]
    {validate : EncLoc → EncQuery → TLWECiphertext n}
    {locs : Fin M → Loc} {services : Fin M → BitVec lS} {query : Query}
    {encLocs : Fin M → EncLoc} {encServices : Fin M → TLWEWord n lS} {encQuery : EncQuery}
    (hdisj : PairwiseDisjoint matchesPred locs)
    (hval : ∀ i : Fin M, IsValidTLWE s (1 / 16) (validate (encLocs i) encQuery)
      (decide (matchesPred (locs i) query)))
    (hserv : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    {κ : Fin M} (hmatch : matchesPred (locs κ) query) :
    IsValidTLWEWord s (1 / 16) (veLoPIREval bs validate encLocs encServices encQuery)
      (services κ) := by
  have hsum := lem_homSum_correct hbs (maskedEntry_valid hbs hval hserv) κ fun i hi ↦ by
    have hnot : ¬ matchesPred (locs i) query := fun hmi ↦ hi (hdisj i κ query hmi hmatch)
    simp [hnot]
  simpa [veLoPIREval, hmatch] using hsum

/-- Decryption form of `thm:VeLoPIR`: `Dec_s(VeLoPIR(...)) = S_κ`. -/
theorem tlweDecryptWord_veLoPIR {n M lS : ℕ} {Loc Query EncLoc EncQuery : Type*}
    {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {matchesPred : Loc → Query → Prop} [∀ loc q, Decidable (matchesPred loc q)]
    {validate : EncLoc → EncQuery → TLWECiphertext n}
    {locs : Fin M → Loc} {services : Fin M → BitVec lS} {query : Query}
    {encLocs : Fin M → EncLoc} {encServices : Fin M → TLWEWord n lS} {encQuery : EncQuery}
    (hdisj : PairwiseDisjoint matchesPred locs)
    (hval : ∀ i : Fin M, IsValidTLWE s (1 / 16) (validate (encLocs i) encQuery)
      (decide (matchesPred (locs i) query)))
    (hserv : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    {κ : Fin M} (hmatch : matchesPred (locs κ) query) :
    tlweDecryptWord s (veLoPIREval bs validate encLocs encServices encQuery) = services κ :=
  tlweDecryptWord_eq_of_isValid (thm_veLoPIR_correct hbs hdisj hval hserv hmatch)

/-- No-match correctness of `VeLoPIR`: if the client query matches no database entry, `VeLoPIR`
outputs a `(1/16)`-valid encryption of `0`. -/
theorem veLoPIR_correct_no_match {n M lS : ℕ} {Loc Query EncLoc EncQuery : Type*}
    {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {matchesPred : Loc → Query → Prop} [∀ loc q, Decidable (matchesPred loc q)]
    {validate : EncLoc → EncQuery → TLWECiphertext n}
    {locs : Fin M → Loc} {services : Fin M → BitVec lS} {query : Query}
    {encLocs : Fin M → EncLoc} {encServices : Fin M → TLWEWord n lS} {encQuery : EncQuery}
    (hval : ∀ i : Fin M, IsValidTLWE s (1 / 16) (validate (encLocs i) encQuery)
      (decide (matchesPred (locs i) query)))
    (hserv : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hnone : ∀ i : Fin M, ¬ matchesPred (locs i) query) :
    IsValidTLWEWord s (1 / 16) (veLoPIREval bs validate encLocs encServices encQuery) 0 :=
  homSum_zero hbs (maskedEntry_valid hbs hval hserv) fun i ↦ by simp [hnone i]

/-- Parallel-optimized `VeLoPIR` (`veLoPIREvalOpt`) correctness under pairwise disjointness. -/
theorem thm_veLoPIROpt_correct {n M lS : ℕ} {Loc Query EncLoc EncQuery : Type*}
    {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {matchesPred : Loc → Query → Prop} [∀ loc q, Decidable (matchesPred loc q)]
    {validate : EncLoc → EncQuery → TLWECiphertext n}
    {locs : Fin M → Loc} {services : Fin M → BitVec lS} {query : Query}
    {encLocs : Fin M → EncLoc} {encServices : Fin M → TLWEWord n lS} {encQuery : EncQuery}
    (hdisj : PairwiseDisjoint matchesPred locs)
    (hval : ∀ i : Fin M, IsValidTLWE s (1 / 16) (validate (encLocs i) encQuery)
      (decide (matchesPred (locs i) query)))
    (hserv : ∀ i : Fin M, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    {κ : Fin M} (hmatch : matchesPred (locs κ) query) :
    IsValidTLWEWord s (1 / 16) (veLoPIREvalOpt bs validate encLocs encServices encQuery)
      (services κ) := by
  have hsum := lem_homSumOpt_correct hbs (maskedEntry_valid hbs hval hserv) κ fun i hi ↦ by
    have hnot : ¬ matchesPred (locs i) query := fun hmi ↦ hi (hdisj i κ query hmi hmatch)
    simp [hnot]
  simpa [veLoPIREvalOpt, hmatch] using hsum

/-! ### 4. Mode-Specific VeLoPIR Instantiations (`IntV`, `CoV`, `IdM`) -/

/-- `VeLoPIR` in Interval Validation (`IntV`) mode (`main.tex:272, 296-305`). -/
noncomputable def veLoPIRIntV {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encBoxes : Fin M → EncryptedIntVBox n lI) (encServices : Fin M → TLWEWord n lS)
    (encX encY : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREval bs (fun box q ↦ intV bs box q.1 q.2) encBoxes encServices (encX, encY)

/-- Parallel-optimized `VeLoPIR` in `IntV` mode (`main.tex:419-458`). -/
noncomputable def veLoPIRIntVOpt {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encBoxes : Fin M → EncryptedIntVBox n lI) (encServices : Fin M → TLWEWord n lS)
    (encX encY : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREvalOpt bs (fun box q ↦ intVOpt bs box q.1 q.2) encBoxes encServices (encX, encY)

/-- `VeLoPIR` in Coordinate Validation (`CoV`) mode (`main.tex:273, 326-336`). -/
noncomputable def veLoPIRCoV {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encPts : Fin M → EncryptedCoVPoint n lI) (encServices : Fin M → TLWEWord n lS)
    (encX encY : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREval bs (fun pt q ↦ coV bs pt q.1 q.2) encPts encServices (encX, encY)

/-- Parallel-optimized `VeLoPIR` in `CoV` mode (`main.tex:430-458`). -/
noncomputable def veLoPIRCoVOpt {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encPts : Fin M → EncryptedCoVPoint n lI) (encServices : Fin M → TLWEWord n lS)
    (encX encY : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREvalOpt bs (fun pt q ↦ coVOpt bs pt q.1 q.2) encPts encServices (encX, encY)

/-- `VeLoPIR` in Identifier Matching (`IdM`) mode (`main.tex:274-277, 333-336`). -/
noncomputable def veLoPIRIdM {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encIds : Fin M → TLWEWord n lI) (encServices : Fin M → TLWEWord n lS)
    (encClientId : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREval bs (fun locId clientId ↦ idM bs locId clientId) encIds encServices encClientId

/-- Parallel-optimized `VeLoPIR` in `IdM` mode (`main.tex:405, 434-458`). -/
noncomputable def veLoPIRIdMOpt {n M lI lS : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (encIds : Fin M → TLWEWord n lI) (encServices : Fin M → TLWEWord n lS)
    (encClientId : TLWEWord n lI) : TLWEWord n lS :=
  veLoPIREvalOpt bs (fun locId clientId ↦ idMOpt bs locId clientId) encIds encServices encClientId

/-- End-to-end correctness of `VeLoPIR` in `IntV` mode (`thm:VeLoPIR` + `thm:bb1`). -/
theorem thm_veLoPIR_intV_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {boxes : Fin M → IntVBox lI} {services : Fin M → BitVec lS} {x y : BitVec lI}
    {encBoxes : Fin M → EncryptedIntVBox n lI} {encServices : Fin M → TLWEWord n lS}
    {encX encY : TLWEWord n lI}
    (hdisj : PairwiseDisjoint (fun (b : IntVBox lI) (q : BitVec lI × BitVec lI) ↦
      b.contains q.1 q.2) boxes)
    (hboxes : ∀ i, IsValidEncryptedIntVBox s (1 / 16) (encBoxes i) (boxes i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y)
    {κ : Fin M} (hmatch : (boxes κ).contains x y) :
    tlweDecryptWord s (veLoPIRIntV bs encBoxes encServices encX encY) = services κ :=
  tlweDecryptWord_veLoPIR hbs
    (matchesPred := fun (b : IntVBox lI) (q : BitVec lI × BitVec lI) ↦ b.contains q.1 q.2)
    (validate := fun (box : EncryptedIntVBox n lI) (q : TLWEWord n lI × TLWEWord n lI) ↦
      intV bs box q.1 q.2)
    (query := (x, y)) (encQuery := (encX, encY)) hdisj
    (fun i ↦ thm_intV_correct hbs (hboxes i) hx hy) hserv hmatch

/-- End-to-end correctness of parallel-optimized `VeLoPIR` in `IntV` mode. -/
theorem thm_veLoPIR_intVOpt_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {boxes : Fin M → IntVBox lI} {services : Fin M → BitVec lS} {x y : BitVec lI}
    {encBoxes : Fin M → EncryptedIntVBox n lI} {encServices : Fin M → TLWEWord n lS}
    {encX encY : TLWEWord n lI}
    (hdisj : PairwiseDisjoint (fun (b : IntVBox lI) (q : BitVec lI × BitVec lI) ↦
      b.contains q.1 q.2) boxes)
    (hboxes : ∀ i, IsValidEncryptedIntVBox s (1 / 16) (encBoxes i) (boxes i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y)
    {κ : Fin M} (hmatch : (boxes κ).contains x y) :
    tlweDecryptWord s (veLoPIRIntVOpt bs encBoxes encServices encX encY) = services κ :=
  tlweDecryptWord_eq_of_isValid <|
    thm_veLoPIROpt_correct hbs
      (matchesPred := fun (b : IntVBox lI) (q : BitVec lI × BitVec lI) ↦ b.contains q.1 q.2)
      (validate := fun (box : EncryptedIntVBox n lI) (q : TLWEWord n lI × TLWEWord n lI) ↦
        intVOpt bs box q.1 q.2)
      (query := (x, y)) (encQuery := (encX, encY)) hdisj
      (fun i ↦ by rw [intVOpt_eq_intV]; exact thm_intV_correct hbs (hboxes i) hx hy)
      hserv hmatch

/-- End-to-end correctness of `VeLoPIR` in `CoV` mode (`thm:VeLoPIR` + `thm:bb2`). -/
theorem thm_veLoPIR_coV_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {pts : Fin M → CoVPoint lI} {services : Fin M → BitVec lS} {x y : BitVec lI}
    {encPts : Fin M → EncryptedCoVPoint n lI} {encServices : Fin M → TLWEWord n lS}
    {encX encY : TLWEWord n lI}
    (hdisj : PairwiseDisjoint (fun (p : CoVPoint lI) (q : BitVec lI × BitVec lI) ↦
      p.matches q.1 q.2) pts)
    (hpts : ∀ i, IsValidEncryptedCoVPoint s (1 / 16) (encPts i) (pts i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y)
    {κ : Fin M} (hmatch : (pts κ).matches x y) :
    tlweDecryptWord s (veLoPIRCoV bs encPts encServices encX encY) = services κ :=
  tlweDecryptWord_veLoPIR hbs
    (matchesPred := fun (p : CoVPoint lI) (q : BitVec lI × BitVec lI) ↦ p.matches q.1 q.2)
    (validate := fun (pt : EncryptedCoVPoint n lI) (q : TLWEWord n lI × TLWEWord n lI) ↦
      coV bs pt q.1 q.2)
    (query := (x, y)) (encQuery := (encX, encY)) hdisj
    (fun i ↦ thm_coV_correct hbs (hpts i) hx hy) hserv hmatch

/-- End-to-end correctness of parallel-optimized `VeLoPIR` in `CoV` mode. -/
theorem thm_veLoPIR_coVOpt_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {pts : Fin M → CoVPoint lI} {services : Fin M → BitVec lS} {x y : BitVec lI}
    {encPts : Fin M → EncryptedCoVPoint n lI} {encServices : Fin M → TLWEWord n lS}
    {encX encY : TLWEWord n lI}
    (hdisj : PairwiseDisjoint (fun (p : CoVPoint lI) (q : BitVec lI × BitVec lI) ↦
      p.matches q.1 q.2) pts)
    (hpts : ∀ i, IsValidEncryptedCoVPoint s (1 / 16) (encPts i) (pts i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hx : IsValidTLWEWord s (1 / 16) encX x) (hy : IsValidTLWEWord s (1 / 16) encY y)
    {κ : Fin M} (hmatch : (pts κ).matches x y) :
    tlweDecryptWord s (veLoPIRCoVOpt bs encPts encServices encX encY) = services κ :=
  tlweDecryptWord_eq_of_isValid <|
    thm_veLoPIROpt_correct hbs
      (matchesPred := fun (p : CoVPoint lI) (q : BitVec lI × BitVec lI) ↦ p.matches q.1 q.2)
      (validate := fun (pt : EncryptedCoVPoint n lI) (q : TLWEWord n lI × TLWEWord n lI) ↦
        coVOpt bs pt q.1 q.2)
      (query := (x, y)) (encQuery := (encX, encY)) hdisj
      (fun i ↦ coVOpt_correct hbs (hpts i) hx hy) hserv hmatch

/-- End-to-end correctness of `VeLoPIR` in `IdM` mode (`main.tex:277, 333-336, 356`). -/
theorem thm_veLoPIR_idM_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ids : Fin M → BitVec lI} {services : Fin M → BitVec lS} {clientId : BitVec lI}
    {encIds : Fin M → TLWEWord n lI} {encServices : Fin M → TLWEWord n lS}
    {encClientId : TLWEWord n lI}
    (hinj : Function.Injective ids)
    (hids : ∀ i, IsValidTLWEWord s (1 / 16) (encIds i) (ids i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hclient : IsValidTLWEWord s (1 / 16) encClientId clientId)
    {κ : Fin M} (hmatch : clientId = ids κ) :
    tlweDecryptWord s (veLoPIRIdM bs encIds encServices encClientId) = services κ :=
  tlweDecryptWord_veLoPIR hbs (matchesPred := fun locId cId ↦ cId = locId)
    (fun _ _ _ hi hj ↦ hinj (hi.symm.trans hj))
    (fun i ↦ cor_idM_correct hbs (hids i) hclient) hserv hmatch

/-- End-to-end correctness of parallel-optimized `VeLoPIR` in `IdM` mode. -/
theorem thm_veLoPIR_idMOpt_correct {n M lI lS : ℕ} {s : TLWESecretKey n}
    {bs : TLWECiphertext n → TLWECiphertext n} (hbs : IsCorrectBootstrap s (1 / 16) bs)
    {ids : Fin M → BitVec lI} {services : Fin M → BitVec lS} {clientId : BitVec lI}
    {encIds : Fin M → TLWEWord n lI} {encServices : Fin M → TLWEWord n lS}
    {encClientId : TLWEWord n lI}
    (hinj : Function.Injective ids)
    (hids : ∀ i, IsValidTLWEWord s (1 / 16) (encIds i) (ids i))
    (hserv : ∀ i, IsValidTLWEWord s (1 / 16) (encServices i) (services i))
    (hclient : IsValidTLWEWord s (1 / 16) encClientId clientId)
    {κ : Fin M} (hmatch : clientId = ids κ) :
    tlweDecryptWord s (veLoPIRIdMOpt bs encIds encServices encClientId) = services κ :=
  tlweDecryptWord_eq_of_isValid <|
    thm_veLoPIROpt_correct hbs (matchesPred := fun locId cId ↦ cId = locId)
      (fun _ _ _ hi hj ↦ hinj (hi.symm.trans hj))
      (fun i ↦ idMOpt_correct hbs (hids i) hclient) hserv hmatch

/-! ### 5. Joint Non-Vacuity Witness Across All Three Operational Modes -/

/-- Unconditional non-degenerate end-to-end witness for `VeLoPIR`: exhibits a 3-entry (`M = 3`),
8-bit database with dimension `n = 2`, nonzero secret key, nonzero torus masks, nonzero bounded
noise `e = 1/32 < 1/16`, pairwise disjoint locations, and distinct nonzero service payloads
(`17#8`, `42#8`, `99#8`) where `IntV`, `CoV`, and `IdM` all recover `42#8` for index `κ = 1`. -/
theorem veLoPIR_nonvacuity_witness :
    ∃ (s : TLWESecretKey 2) (bs : TLWECiphertext 2 → TLWECiphertext 2)
      (encBoxes : Fin 3 → EncryptedIntVBox 2 8)
      (encPts : Fin 3 → EncryptedCoVPoint 2 8)
      (encIds : Fin 3 → TLWEWord 2 8)
      (encServices : Fin 3 → TLWEWord 2 8)
      (encX encY encId : TLWEWord 2 8),
      s ≠ (fun _ ↦ false) ∧
      IsCorrectBootstrap s (1 / 16) bs ∧
      tlweDecryptWord s (veLoPIRIntV bs encBoxes encServices encX encY) = 42#8 ∧
      tlweDecryptWord s (veLoPIRIntVOpt bs encBoxes encServices encX encY) = 42#8 ∧
      tlweDecryptWord s (veLoPIRCoV bs encPts encServices encX encY) = 42#8 ∧
      tlweDecryptWord s (veLoPIRCoVOpt bs encPts encServices encX encY) = 42#8 ∧
      tlweDecryptWord s (veLoPIRIdM bs encIds encServices encId) = 42#8 ∧
      tlweDecryptWord s (veLoPIRIdMOpt bs encIds encServices encId) = 42#8 := by
  rcases nondegenerate_bootstrap_witness with ⟨s, a, bs, hsne, _, hbs, henc⟩
  let encWord : BitVec 8 → TLWEWord 2 8 :=
    fun w j ↦ tlweEncryptWith s a (w.getLsbD j.val) (1 / 32)
  have hencWord : ∀ w : BitVec 8, IsValidTLWEWord s (1 / 16) (encWord w) w :=
    fun w ↦ isValidTLWEWord_of_bits fun j ↦ henc (w.getLsbD j.val)
  let boxes : Fin 3 → IntVBox 8 := fun i ↦
    match i.val with
    | 0 => ⟨0#8, 10#8, 0#8, 10#8⟩
    | 1 => ⟨10#8, 20#8, 10#8, 20#8⟩
    | _ => ⟨20#8, 30#8, 20#8, 30#8⟩
  let pts : Fin 3 → CoVPoint 8 := fun i ↦
    match i.val with
    | 0 => ⟨5#8, 5#8⟩
    | 1 => ⟨15#8, 15#8⟩
    | _ => ⟨25#8, 25#8⟩
  let ids : Fin 3 → BitVec 8 := fun i ↦
    match i.val with
    | 0 => 101#8
    | 1 => 102#8
    | _ => 103#8
  let services : Fin 3 → BitVec 8 := fun i ↦
    match i.val with
    | 0 => 17#8
    | 1 => 42#8
    | _ => 99#8
  let encBoxes : Fin 3 → EncryptedIntVBox 2 8 :=
    fun i ↦ ⟨encWord (boxes i).xLeft, encWord (boxes i).xRight,
             encWord (boxes i).yLeft, encWord (boxes i).yRight⟩
  let encPts : Fin 3 → EncryptedCoVPoint 2 8 :=
    fun i ↦ ⟨encWord (pts i).x, encWord (pts i).y⟩
  let encIds : Fin 3 → TLWEWord 2 8 := fun i ↦ encWord (ids i)
  let encServices : Fin 3 → TLWEWord 2 8 := fun i ↦ encWord (services i)
  have hdisjBox : PairwiseDisjoint
      (fun (b : IntVBox 8) (q : BitVec 8 × BitVec 8) ↦ b.contains q.1 q.2) boxes := by
    intro i j ⟨qx, qy⟩ hi hj
    rw [IntVBox.contains_iff] at hi hj
    fin_cases i <;> fin_cases j <;>
      simp only [boxes, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod] at hi hj ⊢
    all_goals omega
  have hdisjPt : PairwiseDisjoint
      (fun (p : CoVPoint 8) (q : BitVec 8 × BitVec 8) ↦ p.matches q.1 q.2) pts := by
    intro i j ⟨qx, qy⟩ hi hj
    rw [CoVPoint.matches_iff] at hi hj
    rcases hi with ⟨rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [pts] at hj ⊢
  have hinjId : Function.Injective ids := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ids] at hij ⊢
  have hboxesValid : ∀ i, IsValidEncryptedIntVBox s (1 / 16) (encBoxes i) (boxes i) :=
    fun i ↦ isValidEncryptedIntVBox_intro (hencWord _) (hencWord _) (hencWord _) (hencWord _)
  have hptsValid : ∀ i, IsValidEncryptedCoVPoint s (1 / 16) (encPts i) (pts i) :=
    fun i ↦ isValidEncryptedCoVPoint_intro (hencWord _) (hencWord _)
  have hmatchBox : (boxes 1).contains 15#8 15#8 :=
    (IntVBox.contains_iff _ _ _).mpr (by decide)
  have hmatchPt : (pts 1).matches 15#8 15#8 :=
    (CoVPoint.matches_iff _ _ _).mpr ⟨rfl, rfl⟩
  refine ⟨s, bs, encBoxes, encPts, encIds, encServices,
    encWord 15#8, encWord 15#8, encWord 102#8, hsne, hbs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_veLoPIR_intV_correct hbs hdisjBox hboxesValid (fun i ↦ hencWord _)
      (hencWord 15#8) (hencWord 15#8) (κ := 1) hmatchBox
  · exact thm_veLoPIR_intVOpt_correct hbs hdisjBox hboxesValid (fun i ↦ hencWord _)
      (hencWord 15#8) (hencWord 15#8) (κ := 1) hmatchBox
  · exact thm_veLoPIR_coV_correct hbs hdisjPt hptsValid (fun i ↦ hencWord _)
      (hencWord 15#8) (hencWord 15#8) (κ := 1) hmatchPt
  · exact thm_veLoPIR_coVOpt_correct hbs hdisjPt hptsValid (fun i ↦ hencWord _)
      (hencWord 15#8) (hencWord 15#8) (κ := 1) hmatchPt
  · exact thm_veLoPIR_idM_correct hbs hinjId (fun i ↦ hencWord _) (fun i ↦ hencWord _)
      (hencWord 102#8) (κ := 1) rfl
  · exact thm_veLoPIR_idMOpt_correct hbs hinjId (fun i ↦ hencWord _) (fun i ↦ hencWord _)
      (hencWord 102#8) (κ := 1) rfl

end Papers.arxiv_2506_12761
