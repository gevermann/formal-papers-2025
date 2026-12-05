module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeEven

/-!
# Operator Tensor-Embedding Algebra Along Qubit Embeddings

This module defines the Boolean-mask lift `liftMask` and the tensor-embedding `embedMatrix f A` of
an operator `A` on `Q₁` along any qubit embedding `f : Q₁ ↪ Q₂` (acting as the identity outside
`range f`), proves that `embedMatrix f` is a `*`-algebra homomorphism compatible with
`LayeredCircuit.embed`, `pauliXPow`, and `pauliZPow`, and proves commutation with single-qubit
Pauli operators outside `range f`.

## Main definitions

* `Papers.arxiv_2511_10839.liftMask`: lifts a Boolean mask `Q₁ → Bool` along `f : Q₁ ↪ Q₂`.
* `Papers.arxiv_2511_10839.embedMatrix`: tensor-embeds a matrix along `f : Q₁ ↪ Q₂`.

## Main results

* `Papers.arxiv_2511_10839.embedMatrix_mul`, `embedMatrix_conjTranspose`: `*`-algebra homomorphism
  properties of `embedMatrix`.
* `Papers.arxiv_2511_10839.LayeredCircuit.embed_matrix_eq_embedMatrix`: compatibility with
  `LayeredCircuit.embed`.
* `Papers.arxiv_2511_10839.embed_circuit_conj_embedMatrix`: conjugation of embedded operators by
  embedded circuits.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section EmbedMatrixAlgebra

variable {Q₁ Q₂ : Type*}

/-- Characterization of commutation between a Pauli-`X` product `pauliXPow a` and a single-qubit
`Z` operator `pauliZAt q`. -/
theorem commute_pauliXPow_pauliZAt_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (a : Q → Bool) (q : Q) :
    Commute (pauliXPow a) (pauliZAt q) ↔ a q = false := by
  rw [pauliZAt_eq_pauliZPow, Commute, SemiconjBy, pauliZPow_mul_pauliXPow]
  have hdot : a ⬝ᵥ Pi.single q true = a q := by
    rw [dotProduct, Finset.sum_eq_single q
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp only [Pi.single_eq_same]; cases a q <;> decide
  rw [hdot]
  constructor
  · intro h
    cases haq : a q
    · rfl
    · rw [haq, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
      have hzero : pauliXPow a * pauliZPow (Pi.single q true) = 0 := by
        have h2 : (2 : ℂ) • (pauliXPow a * pauliZPow (Pi.single q true)) = 0 := by
          rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hentry := congr_fun (congr_fun hzero a) 0
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hentry
      rw [Finset.sum_eq_single (0 : Q → Bool)
        (fun w _ hw ↦ by simp [pauliZPow_apply, hw]) (by simp)] at hentry
      have haa : a + a = (0 : Q → Bool) := funext fun j ↦ bool_add_self _
      rw [pauliXPow_apply, pauliZPow_apply, haa,
        ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        dotProduct_zero, show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one,
        one_mul] at hentry
      exact (one_ne_zero hentry).elim
  · intro haq; rw [haq, signVal_false, Complex.ofReal_one, one_smul]

/-- Lift a Boolean mask `a : Q₁ → Bool` along `f : Q₁ ↪ Q₂`, setting qubits outside `range f` to
`false`. -/
noncomputable def liftMask (f : Q₁ ↪ Q₂) (a : Q₁ → Bool) : Q₂ → Bool :=
  fun q ↦ by
    classical exact if h : ∃ i : Q₁, f i = q then a h.choose else false

theorem liftMask_apply_range (f : Q₁ ↪ Q₂) (a : Q₁ → Bool) (i : Q₁) :
    liftMask f a (f i) = a i := by
  classical
  have hex : ∃ j : Q₁, f j = f i := ⟨i, rfl⟩
  simp only [liftMask, dite_eq_left hex]
  congr 1; exact f.injective hex.choose_spec

theorem liftMask_apply_not_range (f : Q₁ ↪ Q₂) (a : Q₁ → Bool) {q : Q₂} (hq : ∀ i : Q₁, f i ≠ q) :
    liftMask f a q = false := by
  classical
  have hne : ¬ ∃ i : Q₁, f i = q := fun ⟨i, hi⟩ ↦ hq i hi
  simp only [liftMask, dite_eq_right hne]

theorem liftMask_single [DecidableEq Q₁] [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (i : Q₁) :
    liftMask f (Pi.single i true) = Pi.single (f i) true := by
  funext q
  by_cases hex : ∃ j : Q₁, f j = q
  · obtain ⟨j, rfl⟩ := hex
    rw [liftMask_apply_range]
    by_cases hji : j = i
    · subst hji; simp
    · rw [bool_single_eq_false hji, bool_single_eq_false (f.injective.ne hji)]
  · push Not at hex
    rw [liftMask_apply_not_range f _ hex, bool_single_eq_false (hex i).symm]

/-- Tensor-embedding of a matrix `A` on `Q₁` into `Q₂` along `f : Q₁ ↪ Q₂` (identity on qubits
outside `range f`). -/
noncomputable def embedMatrix (f : Q₁ ↪ Q₂)
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) : Matrix (Q₂ → Bool) (Q₂ → Bool) ℂ :=
  fun y x ↦ by
    classical exact if ∀ q, (∀ i, f i ≠ q) → y q = x q then A (y ∘ f) (x ∘ f) else 0

theorem embedMatrix_apply (f : Q₁ ↪ Q₂)
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) (y x : Q₂ → Bool) :
    embedMatrix f A y x =
      @ite _ (∀ q, (∀ i, f i ≠ q) → y q = x q) (Classical.propDecidable _)
        (A (y ∘ f) (x ∘ f)) 0 := by
  rfl

theorem embedMatrix_add (f : Q₁ ↪ Q₂)
    (A B : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    embedMatrix f (A + B) = embedMatrix f A + embedMatrix f B := by
  classical
  ext y x; simp only [embedMatrix_apply, Matrix.add_apply]; split_ifs <;> simp

theorem embedMatrix_sub (f : Q₁ ↪ Q₂)
    (A B : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    embedMatrix f (A - B) = embedMatrix f A - embedMatrix f B := by
  classical
  ext y x; simp only [embedMatrix_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem embedMatrix_neg (f : Q₁ ↪ Q₂)
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    embedMatrix f (-A) = -embedMatrix f A := by
  classical
  ext y x; simp only [embedMatrix_apply, Matrix.neg_apply]; split_ifs <;> simp

theorem embedMatrix_sum (f : Q₁ ↪ Q₂) {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    embedMatrix f (∑ i ∈ s, g i) = ∑ i ∈ s, embedMatrix f (g i) := by
  classical
  ext y x; simp only [embedMatrix_apply, Matrix.sum_apply]; split_ifs <;> simp

theorem embedMatrix_conjTranspose (f : Q₁ ↪ Q₂)
    (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    (embedMatrix f A)ᴴ = embedMatrix f Aᴴ := by
  classical
  ext y x
  simp only [conjTranspose_apply, embedMatrix_apply]
  by_cases h : ∀ q, (∀ i, f i ≠ q) → y q = x q
  · have h' : ∀ q, (∀ i, f i ≠ q) → x q = y q := fun q hq ↦ (h q hq).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ ∀ q, (∀ i, f i ≠ q) → x q = y q := fun hx ↦ h fun q hq ↦ (hx q hq).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

theorem embedMatrix_mul [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (A B : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    embedMatrix f (A * B) = embedMatrix f A * embedMatrix f B := by
  classical
  ext y x
  rw [embedMatrix_apply, Matrix.mul_apply]
  by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hout), Matrix.mul_apply]
    let S : Finset (Q₂ → Bool) :=
      Finset.univ.filter fun w ↦ ∀ q, (∀ i, f i ≠ q) → w q = x q
    have hsplit : ∑ w : Q₂ → Bool, embedMatrix f A y w * embedMatrix f B w x =
        ∑ w ∈ S, A (y ∘ f) (w ∘ f) * B (w ∘ f) (x ∘ f) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : Q₂ → Bool ↦ ∀ q, (∀ i, f i ≠ q) → w q = x q)]
      have hzero : ∑ w ∈ Finset.univ.filter (fun w : Q₂ → Bool ↦
          ¬ ∀ q, (∀ i, f i ≠ q) → w q = x q),
          embedMatrix f A y w * embedMatrix f B w x = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hnw := (Finset.mem_filter.mp hw).2
          rw [embedMatrix_apply f B, ite_eq_right_of_eq_false _ _ (eq_false hnw), mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwx := (Finset.mem_filter.mp hw).2
      have hyw : ∀ q, (∀ i, f i ≠ q) → y q = w q := fun q hq ↦ (hout q hq).trans (hwx q hq).symm
      rw [embedMatrix_apply f A, embedMatrix_apply f B,
        ite_eq_left_of_eq_true _ _ (eq_true hyw), ite_eq_left_of_eq_true _ _ (eq_true hwx)]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun w _ ↦ w ∘ f) (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ by
        rw [← spliceBits_eq_of_agree_outside f (Finset.mem_filter.mp hw₁).2,
          ← spliceBits_eq_of_agree_outside f (Finset.mem_filter.mp hw₂).2, heq])
      (fun u _ ↦ ⟨spliceBits f x u,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun q hq ↦ spliceBits_apply_not_range f x u hq⟩,
        spliceBits_comp f x u⟩)
      (fun _ _ ↦ rfl)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]
    symm
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    dsimp only
    by_cases hwx : ∀ q, (∀ i, f i ≠ q) → w q = x q
    · have hnyw : ¬ ∀ q, (∀ i, f i ≠ q) → y q = w q := fun hyw ↦
        hout fun q hq ↦ (hyw q hq).trans (hwx q hq)
      rw [embedMatrix_apply f A, ite_eq_right_of_eq_false _ _ (eq_false hnyw), zero_mul]
    · rw [embedMatrix_apply f B, ite_eq_right_of_eq_false _ _ (eq_false hwx), mul_zero]

theorem LayeredCircuit.embed_matrix_eq_embedMatrix [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) :
    (LayeredCircuit.embed f C).matrix = embedMatrix f C.matrix := by
  classical
  ext y x
  rw [LayeredCircuit.embed_matrix_apply, embedMatrix_apply]
  by_cases h : ∀ q, (∀ i, f i ≠ q) → y q = x q <;> simp [h]

theorem embedMatrix_pauliXPow [Fintype Q₁] [Fintype Q₂]
    (f : Q₁ ↪ Q₂) (a : Q₁ → Bool) :
    embedMatrix f (pauliXPow a) = pauliXPow (liftMask f a) := by
  classical
  ext y x
  rw [embedMatrix_apply, pauliXPow_apply, pauliXPow_apply]
  have hiff : (x = y + liftMask f a) ↔
      ((∀ q, (∀ i, f i ≠ q) → y q = x q) ∧ x ∘ f = y ∘ f + a) := by
    constructor
    · intro h
      refine ⟨fun q hq ↦ ?_, funext fun i ↦ ?_⟩
      · have hq' := congr_fun h q
        change x q = (y q ^^ liftMask f a q) at hq'
        rw [hq', liftMask_apply_not_range f a hq]; cases y q <;> decide
      · have hi' := congr_fun h (f i)
        change x (f i) = (y (f i) ^^ liftMask f a (f i)) at hi'
        rw [liftMask_apply_range] at hi'; exact hi'
    · rintro ⟨hout, hin⟩
      funext q
      by_cases hex : ∃ i, f i = q
      · obtain ⟨i, rfl⟩ := hex
        have hi := congr_fun hin i
        change x (f i) = (y (f i) ^^ a i) at hi
        change x (f i) = (y (f i) ^^ liftMask f a (f i))
        rw [liftMask_apply_range]; exact hi
      · push Not at hex
        change x q = (y q ^^ liftMask f a q)
        rw [liftMask_apply_not_range f a hex, hout q hex]; cases x q <;> decide
  by_cases h1 : ∀ q, (∀ i, f i ≠ q) → y q = x q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : x ∘ f = y ∘ f + a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨h1, h2⟩))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h2 (hiff.mp h).2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1 (hiff.mp h).1))]

theorem embedMatrix_pauliZPow [Fintype Q₁] [Fintype Q₂]
    (f : Q₁ ↪ Q₂) (b : Q₁ → Bool) :
    embedMatrix f (pauliZPow b) = pauliZPow (liftMask f b) := by
  classical
  ext y x
  rw [embedMatrix_apply, pauliZPow_apply, pauliZPow_apply]
  have hdot : liftMask f b ⬝ᵥ x = b ⬝ᵥ (x ∘ f) := by
    rw [dotProduct, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Q₂ ↦ ∃ i : Q₁, f i = q)]
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : Q₂ ↦ ¬ ∃ i : Q₁, f i = q),
        liftMask f b q * x q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hnq : ∀ i : Q₁, f i ≠ q := by
          have := (Finset.mem_filter.mp hq).2; push Not at this; exact this
        rw [liftMask_apply_not_range f b hnq]; rfl
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun i _ ↦ f i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)
      (fun _ _ _ _ h ↦ f.injective h)
      (fun q hq ↦ by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hq).2
        exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun i _ ↦ by rw [liftMask_apply_range]; rfl)
  by_cases hyx : y = x
  · subst hyx
    have hout : ∀ q, (∀ i, f i ≠ q) → y q = y q := fun _ _ ↦ rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hout), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), hdot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hne : y ∘ f ≠ x ∘ f := fun h ↦ hyx (by
        rw [← spliceBits_eq_of_agree_outside f hout, h,
          spliceBits_eq_of_agree_outside f fun _ _ ↦ rfl])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]

theorem embedMatrix_pauliXAt [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (i : Q₁) :
    embedMatrix f (pauliXAt i) = pauliXAt (f i) := by
  rw [pauliXAt_eq_pauliXPow, embedMatrix_pauliXPow, liftMask_single, ← pauliXAt_eq_pauliXPow]

theorem embedMatrix_pauliZAt [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (i : Q₁) :
    embedMatrix f (pauliZAt i) = pauliZAt (f i) := by
  rw [pauliZAt_eq_pauliZPow, embedMatrix_pauliZPow, liftMask_single, ← pauliZAt_eq_pauliZPow]

theorem commute_pauliXAt_embedMatrix_of_not_range [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    Commute (pauliXAt q₀) (embedMatrix f A) := by
  classical
  rw [Commute, SemiconjBy]; ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, pauliXAt_eq_pauliXPow]
  let eq₀ : Q₂ → Bool := Pi.single q₀ true
  have h1 : ∑ w : Q₂ → Bool, pauliXPow eq₀ y w * embedMatrix f A w x =
      embedMatrix f A (y + eq₀) x := by
    rw [Finset.sum_eq_single (y + eq₀)
      (fun w _ hw ↦ by
        rw [pauliXPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul])
      (by simp)]
    rw [pauliXPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  have h2 : ∑ w : Q₂ → Bool, embedMatrix f A y w * pauliXPow eq₀ w x =
      embedMatrix f A y (x + eq₀) := by
    rw [Finset.sum_eq_single (x + eq₀)
      (fun w _ hw ↦ by
        rw [pauliXPow_apply]
        have hne : x ≠ w + eq₀ := fun h ↦ hw (by rw [h, add_assoc, boolVec_add_self, add_zero])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
      (by simp)]
    rw [pauliXPow_apply, add_assoc, boolVec_add_self, add_zero,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  rw [h1, h2, embedMatrix_apply, embedMatrix_apply]
  have hcomp_y : (y + eq₀) ∘ f = y ∘ f := funext fun i ↦ by
    change (y (f i) ^^ eq₀ (f i)) = y (f i)
    simp only [eq₀, bool_single_eq_false (hq₀ i)]; cases y (f i) <;> decide
  have hcomp_x : (x + eq₀) ∘ f = x ∘ f := funext fun i ↦ by
    change (x (f i) ^^ eq₀ (f i)) = x (f i)
    simp only [eq₀, bool_single_eq_false (hq₀ i)]; cases x (f i) <;> decide
  have hiff : (∀ q, (∀ i, f i ≠ q) → (y + eq₀) q = x q) ↔
      (∀ q, (∀ i, f i ≠ q) → y q = (x + eq₀) q) := by
    have hxor : ∀ a b c : Bool, (a + c = b) ↔ (a = b + c) := by decide
    constructor
    · intro h q hq; exact (hxor _ _ _).mp (h q hq)
    · intro h q hq; exact (hxor _ _ _).mpr (h q hq)
  rw [hcomp_y, hcomp_x]
  by_cases hcond : ∀ q, (∀ i, f i ≠ q) → y q = (x + eq₀) q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hcond)),
      ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hcond)),
      ite_eq_right_of_eq_false _ _ (eq_false hcond)]

theorem commute_pauliZAt_embedMatrix_of_not_range [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (A : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    Commute (pauliZAt q₀) (embedMatrix f A) := by
  classical
  rw [Commute, SemiconjBy]; ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply, pauliZAt_eq_pauliZPow]
  rw [Finset.sum_eq_single y (fun w _ hw ↦ by
        rw [pauliZPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw.symm), zero_mul])
      (by simp),
    Finset.sum_eq_single x (fun w _ hw ↦ by
        rw [pauliZPow_apply, ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero])
      (by simp)]
  rw [pauliZPow_apply, pauliZPow_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl),
    ite_eq_left_of_eq_true _ _ (eq_true rfl), embedMatrix_apply]
  have hdot : ∀ u : Q₂ → Bool, Pi.single q₀ true ⬝ᵥ u = u q₀ := fun u ↦ by
    rw [dotProduct, Finset.sum_eq_single q₀
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp only [Pi.single_eq_same]; cases u q₀ <;> decide
  rw [hdot y, hdot x]
  by_cases hout : ∀ q, (∀ i, f i ≠ q) → y q = x q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hout), hout q₀ hq₀, mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hout), mul_zero, zero_mul]

theorem embed_circuit_conj_embedMatrix [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) (H : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ) :
    (LayeredCircuit.embed f C).matrix * embedMatrix f H * (LayeredCircuit.embed f C).matrixᴴ =
      embedMatrix f (C.matrix * H * C.matrixᴴ) := by
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix, embedMatrix_conjTranspose, ← embedMatrix_mul,
    ← embedMatrix_mul]

theorem embed_circuit_conj_pauliXAt_mul [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) (H : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ)
    {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    (LayeredCircuit.embed f C).matrix * (pauliXAt q₀ * embedMatrix f H) *
        (LayeredCircuit.embed f C).matrixᴴ =
      pauliXAt q₀ * embedMatrix f (C.matrix * H * C.matrixᴴ) := by
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix]
  have hcomm := (commute_pauliXAt_embedMatrix_of_not_range f C.matrix hq₀).eq
  calc embedMatrix f C.matrix * (pauliXAt q₀ * embedMatrix f H) * (embedMatrix f C.matrix)ᴴ
      = (embedMatrix f C.matrix * pauliXAt q₀) * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ := by simp [Matrix.mul_assoc]
    _ = (pauliXAt q₀ * embedMatrix f C.matrix) * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ := by rw [← hcomm]
    _ = pauliXAt q₀ * (embedMatrix f C.matrix * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ) := by simp [Matrix.mul_assoc]
    _ = pauliXAt q₀ * embedMatrix f (C.matrix * H * C.matrixᴴ) := by
        rw [embedMatrix_conjTranspose, ← embedMatrix_mul, ← embedMatrix_mul]

theorem embed_circuit_conj_pauliZAt_mul [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁) (H : Matrix (Q₁ → Bool) (Q₁ → Bool) ℂ)
    {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    (LayeredCircuit.embed f C).matrix * (pauliZAt q₀ * embedMatrix f H) *
        (LayeredCircuit.embed f C).matrixᴴ =
      pauliZAt q₀ * embedMatrix f (C.matrix * H * C.matrixᴴ) := by
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix]
  have hcomm := (commute_pauliZAt_embedMatrix_of_not_range f C.matrix hq₀).eq
  calc embedMatrix f C.matrix * (pauliZAt q₀ * embedMatrix f H) * (embedMatrix f C.matrix)ᴴ
      = (embedMatrix f C.matrix * pauliZAt q₀) * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ := by simp [Matrix.mul_assoc]
    _ = (pauliZAt q₀ * embedMatrix f C.matrix) * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ := by rw [← hcomm]
    _ = pauliZAt q₀ * (embedMatrix f C.matrix * embedMatrix f H *
          (embedMatrix f C.matrix)ᴴ) := by simp [Matrix.mul_assoc]
    _ = pauliZAt q₀ * embedMatrix f (C.matrix * H * C.matrixᴴ) := by
        rw [embedMatrix_conjTranspose, ← embedMatrix_mul, ← embedMatrix_mul]

theorem embed_circuit_conj_pauliXAt_of_not_range
    [Fintype Q₂] [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁)
    {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    (LayeredCircuit.embed f C).matrix * pauliXAt q₀ * (LayeredCircuit.embed f C).matrixᴴ =
      pauliXAt q₀ := by
  classical
  have : Finite Q₁ := Finite.of_injective f f.injective
  have : Fintype Q₁ := Fintype.ofFinite Q₁
  have hU := (LayeredCircuit.embed f C).matrix_mem_unitaryGroup
  have hUU : (LayeredCircuit.embed f C).matrix * (LayeredCircuit.embed f C).matrixᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hcomm := (commute_pauliXAt_embedMatrix_of_not_range f C.matrix hq₀).eq
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix] at hUU ⊢
  calc embedMatrix f C.matrix * pauliXAt q₀ * (embedMatrix f C.matrix)ᴴ
      = pauliXAt q₀ * embedMatrix f C.matrix * (embedMatrix f C.matrix)ᴴ := by rw [← hcomm]
    _ = pauliXAt q₀ * (embedMatrix f C.matrix * (embedMatrix f C.matrix)ᴴ) := by
        rw [Matrix.mul_assoc]
    _ = pauliXAt q₀ := by rw [hUU, Matrix.mul_one]

theorem embed_circuit_conj_pauliZAt_of_not_range
    [Fintype Q₂] [DecidableEq Q₂] (f : Q₁ ↪ Q₂) (C : LayeredCircuit Q₁)
    {q₀ : Q₂} (hq₀ : ∀ i : Q₁, f i ≠ q₀) :
    (LayeredCircuit.embed f C).matrix * pauliZAt q₀ * (LayeredCircuit.embed f C).matrixᴴ =
      pauliZAt q₀ := by
  classical
  have : Finite Q₁ := Finite.of_injective f f.injective
  have : Fintype Q₁ := Fintype.ofFinite Q₁
  have hU := (LayeredCircuit.embed f C).matrix_mem_unitaryGroup
  have hUU : (LayeredCircuit.embed f C).matrix * (LayeredCircuit.embed f C).matrixᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hcomm := (commute_pauliZAt_embedMatrix_of_not_range f C.matrix hq₀).eq
  rw [LayeredCircuit.embed_matrix_eq_embedMatrix] at hUU ⊢
  calc embedMatrix f C.matrix * pauliZAt q₀ * (embedMatrix f C.matrix)ᴴ
      = pauliZAt q₀ * embedMatrix f C.matrix * (embedMatrix f C.matrix)ᴴ := by rw [← hcomm]
    _ = pauliZAt q₀ * (embedMatrix f C.matrix * (embedMatrix f C.matrix)ᴴ) := by
        rw [Matrix.mul_assoc]
    _ = pauliZAt q₀ := by rw [hUU, Matrix.mul_one]

end EmbedMatrixAlgebra

end Papers.arxiv_2511_10839
