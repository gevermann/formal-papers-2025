module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.InfinitePauli

/-!
# Infinite-Lattice Clifford Product and Shift-Move Conjugation Calculus

Develops generic `lpQubitSpace` Clifford-gate products (`lpCzProd`, `lpHadamardProd`,
`lpCxStaircase`, `lpShiftMove`) and exact `Unitary.conjStarAlgAut` Pauli-word conjugation
laws over finite integer windows `lpWindow N`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section GenericLpCliffordCalculus

variable {Λ : Type*}

private lemma lpConj_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u v : unitary A) (x : A) : Unitary.conjStarAlgAut ℂ A (u * v) x =
      Unitary.conjStarAlgAut ℂ A u (Unitary.conjStarAlgAut ℂ A v x) := by rw [map_mul]; rfl
private lemma lpConj_star {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) (x : A) :
    Unitary.conjStarAlgAut ℂ A (star u) (Unitary.conjStarAlgAut ℂ A u x) = x := by
  rw [← lpConj_mul, Unitary.star_mul_self, map_one]; rfl
private lemma lpSymmDiff_empty_right {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s ∅ = s := by rw [← Finset.bot_eq_empty, symmDiff_bot]
private lemma lpEmpty_symmDiff {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff ∅ s = s := by rw [symmDiff_comm, lpSymmDiff_empty_right]
private lemma lpPauliZProdOp_mul_lpPauliXProdOp [DecidableEq Λ] (sx sz : Finset Λ) :
    lpPauliZProdOp sz * lpPauliXProdOp sx =
      ((-1 : ℂ) ^ (sx ∩ sz).card) • (lpPauliXProdOp sx * lpPauliZProdOp sz) := by
  have h := congr_arg (((-1 : ℂ) ^ (sx ∩ sz).card) • ·)
    (lpPauliXProdOp_mul_lpPauliZProdOp_comm sx sz)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h
  exact h.symm
private lemma commute_lpPauliWord [DecidableEq Λ] {sx₁ sz₁ sx₂ sz₂ : Finset Λ}
    (h12 : (sx₁ ∩ sz₂).card = (sx₂ ∩ sz₁).card) :
    Commute (lpPauliXProdOp sx₁ * lpPauliZProdOp sz₁)
      (lpPauliXProdOp sx₂ * lpPauliZProdOp sz₂) := by
  rw [Commute, SemiconjBy, mul_assoc, ← mul_assoc (lpPauliZProdOp sz₁),
    lpPauliZProdOp_mul_lpPauliXProdOp]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc (lpPauliXProdOp sx₁), lpPauliXProdOp_comm sx₁ sx₂, lpPauliZProdOp_comm sz₁ sz₂,
    ← h12]; symm; rw [mul_assoc, ← mul_assoc (lpPauliZProdOp sz₂),
    lpPauliZProdOp_mul_lpPauliXProdOp]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]

lemma lpHadamardUnitary_mul_comm (i j : Λ) :
    Commute (lpHadamardUnitary i) (lpHadamardUnitary j) := by
  classical
  ext1; simp only [MulMemClass.coe_mul, coe_lpHadamardUnitary]
  by_cases hij : i = j; · subst hij; rfl
  have hXZ (a b : Λ) (hab : a ≠ b) : lpPauliXOp a * lpPauliZOp b = lpPauliZOp b * lpPauliXOp a := by
    simpa [show ({a} : Finset Λ) ∩ {b} = ∅ by ext k; simp [hab]] using
      lpPauliXProdOp_mul_lpPauliZProdOp_comm {a} {b}
  have hXX : lpPauliXOp i * lpPauliXOp j = lpPauliXOp j * lpPauliXOp i := by
    rw [← lpPauliXProdOp_singleton, ← lpPauliXProdOp_singleton, lpPauliXProdOp_comm]
  rw [lpHadamardOp_def, lpHadamardOp_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm]; congr 1; simp only [add_mul, mul_add]
  rw [hXX, lpPauliZOp_comm i j, hXZ i j hij, hXZ j i (Ne.symm hij)]; abel_nf

lemma lpCzUnitary_mul_comm (a b c d : Λ) : Commute (lpCzUnitary a b) (lpCzUnitary c d) := by
  ext1; ext ψ x; simp only [MulMemClass.coe_mul, coe_lpCzUnitary, mul_apply_eq_comp,
    lpCzOp_apply, mul_left_comm]

/-- Symmetric-difference fold over a finset. -/
def lpSymmDiffFold {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) : Finset β :=
  let _ : Std.Commutative (symmDiff : Finset β → Finset β → Finset β) := ⟨symmDiff_comm⟩
  let _ : Std.Associative (symmDiff : Finset β → Finset β → Finset β) := ⟨symmDiff_assoc⟩
  s.fold symmDiff ∅ f
@[simp] lemma lpSymmDiffFold_empty {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    lpSymmDiffFold (∅ : Finset α) f = ∅ := by classical exact Finset.fold_empty
lemma lpSymmDiffFold_insert {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α}
    {a : α} (ha : a ∉ s) (f : α → Finset β) :
    lpSymmDiffFold (insert a s) f = symmDiff (f a) (lpSymmDiffFold s f) := by
  classical exact Finset.fold_insert ha
lemma mem_lpSymmDiffFold_iff {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (b : β) : b ∈ lpSymmDiffFold s f ↔ Odd (s.filter (fun a ↦ b ∈ f a)).card := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [lpSymmDiffFold_insert ha, Finset.mem_symmDiff, ih, Finset.filter_insert]
      by_cases hb : b ∈ f a
      · simp [hb, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1),
          Nat.odd_add_one]
      · simp [hb]

/-- Product of commuting controlled-$Z$ gates over `edges : Finset (Λ × Λ)`. -/
noncomputable def lpCzProd (edges : Finset (Λ × Λ)) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  edges.noncommProd (fun e ↦ lpCzUnitary e.1 e.2) (fun _ _ _ _ _ ↦ lpCzUnitary_mul_comm _ _ _ _)
lemma lpCzProd_def (edges : Finset (Λ × Λ)) : lpCzProd edges = edges.noncommProd
    (fun e ↦ lpCzUnitary e.1 e.2) (fun _ _ _ _ _ ↦ lpCzUnitary_mul_comm _ _ _ _) := by rfl
lemma lpCzProd_empty : lpCzProd (∅ : Finset (Λ × Λ)) = 1 := Finset.noncommProd_empty _ _
lemma lpCzProd_insert [DecidableEq Λ] {edges : Finset (Λ × Λ)} {e : Λ × Λ} (he : e ∉ edges) :
    lpCzProd (insert e edges) = lpCzUnitary e.1 e.2 * lpCzProd edges :=
  Finset.noncommProd_insert_of_notMem edges e _ _ he
lemma lpCzProd_mul_lpCzProd [DecidableEq Λ] (E₁ E₂ : Finset (Λ × Λ)) :
    lpCzProd E₁ * lpCzProd E₂ = lpCzProd (symmDiff E₁ E₂) := by
  induction E₁ using Finset.induction_on with
  | empty => rw [lpCzProd_empty, one_mul, ← Finset.bot_eq_empty, bot_symmDiff]
  | insert e E₁ he ih =>
      rw [lpCzProd_insert he, mul_assoc, ih]; by_cases he2 : e ∈ E₂
      · have h1 : e ∈ symmDiff E₁ E₂ := Finset.mem_symmDiff.mpr (Or.inr ⟨he2, he⟩)
        conv_lhs => rhs; rw [← Finset.insert_erase h1, lpCzProd_insert (Finset.notMem_erase e _)]
        rw [← mul_assoc, lpCzUnitary_mul_self, one_mul, show (symmDiff E₁ E₂).erase e =
          symmDiff (insert e E₁) E₂ by ext x; by_cases hx : x = e <;>
          simp [Finset.mem_symmDiff, hx, he, he2]]
      · rw [show symmDiff (insert e E₁) E₂ = insert e (symmDiff E₁ E₂) by
          ext x; by_cases hx : x = e <;> simp [Finset.mem_symmDiff, hx, he, he2],
          lpCzProd_insert (by simp [Finset.mem_symmDiff, he, he2])]

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpCzProd edges`. -/
theorem conjStarAlgAut_lpCzProd [DecidableEq Λ] (edges : Finset (Λ × Λ))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzProd edges) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      ((-1 : ℂ) ^ (edges.filter (fun e ↦ e.1 ∈ sx ∧ e.2 ∈ sx)).card) •
        (lpPauliXProdOp sx * lpPauliZProdOp (symmDiff sz (lpSymmDiffFold edges
          (fun e ↦ symmDiff (if e.1 ∈ sx then {e.2} else ∅)
            (if e.2 ∈ sx then {e.1} else ∅))))) := by
  induction edges using Finset.induction_on with
  | empty => simp [lpCzProd_empty, lpSymmDiff_empty_right]
  | insert e edges he ih =>
      rw [lpCzProd_insert he, lpConj_mul, ih (fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)),
        map_smul, conjStarAlgAut_lpCzUnitary_lpPauliWord (hne e (Finset.mem_insert_self e edges)),
        smul_smul, lpSymmDiffFold_insert he, Finset.filter_insert, symmDiff_assoc, symmDiff_assoc,
        symmDiff_comm (lpSymmDiffFold edges _), ← symmDiff_assoc]
      congr 1; by_cases hep : e.1 ∈ sx ∧ e.2 ∈ sx
      · simp [hep, Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1),
          pow_succ', mul_comm]
      · simp [hep]

/-- Product of commuting sitewise Hadamard gates over `S : Finset Λ`. -/
noncomputable def lpHadamardProd (S : Finset Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  S.noncommProd lpHadamardUnitary (fun _ _ _ _ _ ↦ lpHadamardUnitary_mul_comm _ _)
lemma lpHadamardProd_def (S : Finset Λ) : lpHadamardProd S =
    S.noncommProd lpHadamardUnitary (fun _ _ _ _ _ ↦ lpHadamardUnitary_mul_comm _ _) := by rfl
lemma lpHadamardProd_empty : lpHadamardProd (∅ : Finset Λ) = 1 := Finset.noncommProd_empty _ _
lemma lpHadamardProd_insert [DecidableEq Λ] {S : Finset Λ} {i : Λ} (hi : i ∉ S) :
    lpHadamardProd (insert i S) = lpHadamardUnitary i * lpHadamardProd S :=
  Finset.noncommProd_insert_of_notMem S i _ _ hi
lemma lpHadamardProd_image [DecidableEq Λ] {α : Type*} (S : Finset α) (f : α → Λ)
    (hf : Function.Injective f) :
    lpHadamardProd (S.image f) = S.noncommProd (fun a ↦ lpHadamardUnitary (f a))
      (fun _ _ _ _ _ ↦ lpHadamardUnitary_mul_comm _ _) := by
  classical induction S using Finset.induction_on with
  | empty =>
      rw [Finset.image_empty, lpHadamardProd_empty]
      exact (Finset.noncommProd_empty (fun a ↦ lpHadamardUnitary (f a)) _).symm
  | insert a S ha ih =>
      have hfa : f a ∉ S.image f := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨b, hb, hfab⟩; exact ha (hf hfab ▸ hb)
      rw [Finset.image_insert, lpHadamardProd_insert hfa, ih]
      exact ((Finset.noncommProd_insert_of_notMem S a (fun x ↦ lpHadamardUnitary (f x))
        (fun _ _ _ _ _ ↦ lpHadamardUnitary_mul_comm _ _) ha).trans (congrArg _
        (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _))).symm

private lemma lpSymmDiff_hadamard_set_eq {α : Type*} [DecidableEq α] (S sx sz : Finset α)
    {i : α} (hi : i ∉ S) :
    (if (i ∈ symmDiff sx (S ∩ symmDiff sx sz)) ≠ (i ∈ symmDiff sz (S ∩ symmDiff sx sz)) then
      symmDiff (symmDiff sx (S ∩ symmDiff sx sz)) {i} else symmDiff sx (S ∩ symmDiff sx sz)) =
      symmDiff sx (insert i S ∩ symmDiff sx sz) := by
  ext j; by_cases hj : j = i
  · subst hj; by_cases h1 : j ∈ sx <;> by_cases h2 : j ∈ sz <;>
      simp [Finset.mem_symmDiff, hi, h1, h2]
  · split_ifs <;> simp [Finset.mem_symmDiff, hj]

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpHadamardProd S`. -/
theorem conjStarAlgAut_lpHadamardProd [DecidableEq Λ] (S sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardProd S) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      ((-1 : ℂ) ^ (S ∩ sx ∩ sz).card) •
        (lpPauliXProdOp (symmDiff sx (S ∩ symmDiff sx sz)) *
          lpPauliZProdOp (symmDiff sz (S ∩ symmDiff sx sz))) := by
  induction S using Finset.induction_on with
  | empty => simp [lpHadamardProd_empty, lpSymmDiff_empty_right]
  | insert i S hi ih =>
      rw [lpHadamardProd_insert hi, lpConj_mul, ih, map_smul,
        conjStarAlgAut_lpHadamardUnitary_lpPauliWord, smul_smul]
      have hzset : (if (i ∈ symmDiff sx (S ∩ symmDiff sx sz)) ≠
              (i ∈ symmDiff sz (S ∩ symmDiff sx sz)) then
            symmDiff (symmDiff sz (S ∩ symmDiff sx sz)) {i}
          else symmDiff sz (S ∩ symmDiff sx sz)) =
          symmDiff sz (insert i S ∩ symmDiff sx sz) := by
        simpa only [symmDiff_comm sx sz, ne_comm] using lpSymmDiff_hadamard_set_eq S sz sx hi
      rw [lpSymmDiff_hadamard_set_eq S sx sz hi, hzset]; congr 1
      have hix : i ∈ symmDiff sx (S ∩ symmDiff sx sz) ↔ i ∈ sx := by simp [Finset.mem_symmDiff, hi]
      have hiz : i ∈ symmDiff sz (S ∩ symmDiff sx sz) ↔ i ∈ sz := by simp [Finset.mem_symmDiff, hi]
      by_cases hxp : i ∈ sx ∧ i ∈ sz
      · rw [show insert i S ∩ sx ∩ sz = insert i (S ∩ (sx ∩ sz)) by
            ext j; by_cases hj : j = i <;> simp [hj, hxp],
          Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_inter.mp h).1), pow_succ']
        simp [hix, hiz, hxp, Finset.inter_assoc, mul_comm]
      · simp [hix, hiz, hxp, show insert i S ∩ sx ∩ sz = S ∩ sx ∩ sz by
          ext j; by_cases hj : j = i <;> simp [hj, hxp]]

/-- Controlled-$X$ staircase `CX_{f(b), f(b-1)} * ... * CX_{f(a), f(a-1)}` over `a ≤ b`. -/
noncomputable def lpCxStaircase (a b : ℤ) (f : ℤ → Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  ((List.range (b + 1 - a).toNat).map (fun k : ℕ ↦ a + (k : ℤ))).foldr
    (fun j acc ↦ acc * lpCxUnitary (f j) (f (j - 1))) 1
lemma lpCxStaircase_def (a b : ℤ) (f : ℤ → Λ) : lpCxStaircase a b f =
    ((List.range (b + 1 - a).toNat).map (fun k : ℕ ↦ a + (k : ℤ))).foldr
      (fun j acc ↦ acc * lpCxUnitary (f j) (f (j - 1))) 1 := by rfl
lemma lpCxStaircase_of_lt {a b : ℤ} (hab : b < a) (f : ℤ → Λ) : lpCxStaircase a b f = 1 := by
  simp [lpCxStaircase_def, Int.toNat_of_nonpos (by omega : b + 1 - a ≤ 0)]
private lemma lpFoldr_mul_unitary {M : Type*} [Monoid M] (g : ℤ → M) (z : M) (l : List ℤ) :
    l.foldr (fun k acc ↦ acc * g k) z = z * l.foldr (fun k acc ↦ acc * g k) 1 := by
  induction l with | nil => simp | cons _ _ ih => simp only [List.foldr_cons]; rw [ih, mul_assoc]
lemma lpCxStaircase_succ {a b : ℤ} (hab : a ≤ b + 1) (f : ℤ → Λ) :
    lpCxStaircase a (b + 1) f = lpCxUnitary (f (b + 1)) (f b) * lpCxStaircase a b f := by
  rw [lpCxStaircase_def, show (b + 1 + 1 - a).toNat = (b + 1 - a).toNat + 1 by omega,
    List.range_succ, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
    List.foldr_nil, one_mul, show a + ((b + 1 - a).toNat : ℤ) = b + 1 by omega,
    add_sub_cancel_right, lpFoldr_mul_unitary (fun k ↦ lpCxUnitary (f k) (f (k - 1)))]; rfl

/-- Transformed Pauli-$X$ support after `lpCxStaircase a b f`. -/
def lpCxStaircaseXSet [DecidableEq Λ] (a b : ℤ) (f : ℤ → Λ) (sx : Finset Λ) : Finset Λ :=
  symmDiff sx (((Finset.Icc a b).filter (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)))
/-- Transformed Pauli-$Z$ support after `lpCxStaircase a b f`. -/
def lpCxStaircaseZSet [DecidableEq Λ] (a b : ℤ) (f : ℤ → Λ) (sz : Finset Λ) : Finset Λ :=
  (sz \ (Finset.Icc a b).image f) ∪ ((Finset.Icc a b).filter
    (fun k ↦ Odd ((Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz)).card)).image f

private lemma mem_lpCxStaircaseZSet_of_mem [DecidableEq Λ] {a b : ℤ} (f : ℤ → Λ)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (sz : Finset Λ) {k : ℤ} (hk1 : a ≤ k) (hk2 : k ≤ b) :
    f k ∈ lpCxStaircaseZSet a b f sz ↔
      Odd ((Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz)).card := by
  rw [lpCxStaircaseZSet, Finset.mem_union, Finset.mem_sdiff]
  simp only [Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hk1, hk2⟩), not_true_eq_false,
    and_false, false_or, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨j, ⟨⟨_, hj2⟩, ho⟩, h⟩ ↦ hinj ⟨by omega, hj2⟩ ⟨by omega, hk2⟩ h ▸ ho,
    fun ho ↦ ⟨k, ⟨⟨hk1, hk2⟩, ho⟩, rfl⟩⟩

private lemma mem_lpCxStaircaseZSet_of_notMem [DecidableEq Λ] {a b : ℤ} (f : ℤ → Λ)
    (sz : Finset Λ) {q : Λ} (hq : ∀ k ∈ Finset.Icc a b, f k ≠ q) :
    q ∈ lpCxStaircaseZSet a b f sz ↔ q ∈ sz := by
  rw [lpCxStaircaseZSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
  exact ⟨fun | Or.inl ⟨h, _⟩ => h
             | Or.inr ⟨k, hk, h⟩ => absurd h (hq k (Finset.mem_filter.mp hk).1),
    fun h ↦ Or.inl ⟨h, fun ⟨k, hk, hfk⟩ ↦ hq k hk hfk⟩⟩

private lemma conjStarAlgAut_lpCxStaircase_add [DecidableEq Λ] (a : ℤ) (f : ℤ → Λ)
    (d : ℕ) (hinj : Set.InjOn f (Set.Icc (a - 1) (a - 1 + (d : ℤ)))) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxStaircase a (a - 1 + (d : ℤ)) f) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp (lpCxStaircaseXSet a (a - 1 + (d : ℤ)) f sx) *
        lpPauliZProdOp (lpCxStaircaseZSet a (a - 1 + (d : ℤ)) f sz) := by
  induction d with
  | zero =>
      rw [Nat.cast_zero, add_zero, lpCxStaircase_of_lt (by omega : a - 1 < a), map_one,
        lpCxStaircaseXSet, lpCxStaircaseZSet,
        Finset.Icc_eq_empty (by omega : ¬ a ≤ a - 1)]; simp [lpSymmDiff_empty_right]
  | succ d ih =>
      have hinj_p := hinj.mono (Set.Icc_subset_Icc_right (by omega : a - 1 + (d : ℤ) ≤ _))
      have hstep := lpCxStaircase_succ (a := a) (b := a - 1 + (d : ℤ)) (by omega) f
      rw [show a - 1 + ((d + 1 : ℕ) : ℤ) = a - 1 + (d : ℤ) + 1 by omega] at hinj ⊢
      have hne : f (a - 1 + (d : ℤ) + 1) ≠ f (a - 1 + (d : ℤ)) := fun h ↦ by
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
      rw [hstep, lpConj_mul, ih hinj_p, conjStarAlgAut_lpCxUnitary_lpPauliWord hne]
      have hx_not (m : ℤ) (hm : a - 1 + (d : ℤ) ≤ m ∧ m ≤ a - 1 + (d : ℤ) + 1) :
          f m ∉ ((Finset.Icc a (a - 1 + (d : ℤ))).filter
            (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)) := fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨j, hj, hfeq⟩
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfeq; omega
      have hx_top : f (a - 1 + (d : ℤ) + 1) ∈ lpCxStaircaseXSet a (a - 1 + (d : ℤ)) f sx ↔
          f (a - 1 + (d : ℤ) + 1) ∈ sx := by
        rw [lpCxStaircaseXSet, Finset.mem_symmDiff]
        simp [hx_not (a - 1 + (d : ℤ) + 1) ⟨by omega, le_rfl⟩]
      have hz_mid : f (a - 1 + (d : ℤ)) ∈ lpCxStaircaseZSet a (a - 1 + (d : ℤ)) f sz ↔
          Odd ((Finset.Icc (a - 1) (a - 1 + (d : ℤ))).filter (fun j ↦ f j ∈ sz)).card := by
        by_cases hd0 : d = 0
        · subst hd0; rw [Nat.cast_zero, add_zero, mem_lpCxStaircaseZSet_of_notMem f sz
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega), Finset.Icc_self,
            Finset.filter_singleton]; split_ifs with h <;> simp [h, Nat.odd_iff]
        · exact mem_lpCxStaircaseZSet_of_mem f hinj_p sz (by omega) le_rfl
      have hz_top : f (a - 1 + (d : ℤ) + 1) ∈ lpCxStaircaseZSet a (a - 1 + (d : ℤ)) f sz ↔
          f (a - 1 + (d : ℤ) + 1) ∈ sz := mem_lpCxStaircaseZSet_of_notMem f sz fun k hk h ↦ by
        rw [Finset.mem_Icc] at hk
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
      have hIcc (k : ℤ) (hk : k ≤ a - 1 + (d : ℤ) + 1) :
          Finset.Icc k (a - 1 + (d : ℤ) + 1) =
            insert (a - 1 + (d : ℤ) + 1) (Finset.Icc k (a - 1 + (d : ℤ))) := by
        ext j; simp [Finset.mem_Icc]; omega
      refine congrArg₂ (· * ·) (congrArg lpPauliXProdOp ?_) (congrArg lpPauliZProdOp ?_)
      · simp only [hx_top]; rw [lpCxStaircaseXSet, lpCxStaircaseXSet, hIcc a (by omega),
          Finset.filter_insert]
        have hnb := hx_not (a - 1 + (d : ℤ)) ⟨le_rfl, by omega⟩
        ext q; by_cases hq : q = f (a - 1 + (d : ℤ))
        · subst hq; by_cases hf : f (a - 1 + (d : ℤ) + 1) ∈ sx <;>
            simp [Finset.mem_symmDiff, hnb, hf]
        · rw [Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_symmDiff]
          split_ifs <;> simp [hq]
      · ext q; rw [Finset.mem_symmDiff]; simp only [hz_mid]
        by_cases hq : q = f (a - 1 + (d : ℤ) + 1)
        · subst hq; rw [hz_top, mem_lpCxStaircaseZSet_of_mem f hinj sz (by omega) (by omega),
            hIcc (a - 1) (by omega), Finset.filter_insert]
          have hn : a - 1 + (d : ℤ) + 1 ∉
              (Finset.Icc (a - 1) (a - 1 + (d : ℤ))).filter (fun j ↦ f j ∈ sz) := by simp
          by_cases hf : f (a - 1 + (d : ℤ) + 1) ∈ sz <;> by_cases ho :
              Odd ((Finset.Icc (a - 1) (a - 1 + (d : ℤ))).filter (fun j ↦ f j ∈ sz)).card <;>
            simp [hf, ho, Finset.card_insert_of_notMem hn, Nat.odd_add_one]
        · have hnot : q ∉ (if Odd ((Finset.Icc (a - 1) (a - 1 + (d : ℤ))).filter
              (fun j ↦ f j ∈ sz)).card then ({f (a - 1 + (d : ℤ) + 1)} : Finset Λ) else ∅) := by
            split_ifs <;> simp [hq]
          simp only [hnot, not_false_eq_true, and_true, false_and, or_false]
          by_cases hmem : ∃ k ∈ Finset.Icc a (a - 1 + (d : ℤ)), f k = q
          · rcases hmem with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk
            rw [mem_lpCxStaircaseZSet_of_mem f hinj_p sz hk.1 hk.2,
              mem_lpCxStaircaseZSet_of_mem f hinj sz hk.1 (by omega)]
          · push Not at hmem; rw [mem_lpCxStaircaseZSet_of_notMem f sz hmem,
              mem_lpCxStaircaseZSet_of_notMem f sz fun k hk h ↦ by
                rw [Finset.mem_Icc] at hk; by_cases hk' : k = a - 1 + (d : ℤ) + 1
                · subst hk'; exact hq h.symm
                · exact hmem k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩) h]

/-- Exact Pauli-word conjugation under `lpCxStaircase a b f` for `f` injective on `[a - 1, b]`.
-/
theorem conjStarAlgAut_lpCxStaircase [DecidableEq Λ] {a b : ℤ} (f : ℤ → Λ)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxStaircase a b f) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp (lpCxStaircaseXSet a b f sx) *
        lpPauliZProdOp (lpCxStaircaseZSet a b f sz) := by
  by_cases hba : b < a
  · rw [lpCxStaircase_of_lt hba, lpCxStaircaseXSet, lpCxStaircaseZSet,
      Finset.Icc_eq_empty (by omega : ¬ a ≤ b)]; simp [lpSymmDiff_empty_right]
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - (a - 1))
    rw [show b = a - 1 + (d : ℤ) by omega] at hinj ⊢
    exact conjStarAlgAut_lpCxStaircase_add a f d hinj sx sz

/-- Symmetric integer window `[-N, N]`. -/
def lpWindow (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
lemma lpWindow_def (N : ℕ) : lpWindow N = Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl
@[simp] lemma mem_lpWindow {N : ℕ} {j : ℤ} :
    j ∈ lpWindow N ↔ -(N : ℤ) ≤ j ∧ j ≤ (N : ℤ) := by simp [lpWindow_def]

/-- Controlled-$Z$ edges of `lpShiftMove N f g`. -/
def lpShiftCzEdges [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) : Finset (Λ × Λ) :=
  (lpWindow N).biUnion (fun j ↦ {(f j, g j), (f j, g (j + 1))})
lemma lpShiftCzEdges_def [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) :
    lpShiftCzEdges N f g = (lpWindow N).biUnion (fun j ↦ {(f j, g j), (f j, g (j + 1))}) := by
  rfl

lemma lpCzProd_shiftEdges [DecidableEq Λ] (S : Finset ℤ) (f g : ℤ → Λ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    lpCzProd (S.biUnion (fun j ↦ {(f j, g j), (f j, g (j + 1))})) =
      S.noncommProd (fun j ↦ lpCzUnitary (f j) (g (j + 1)) * lpCzUnitary (f j) (g j))
        (fun _ _ _ _ _ ↦ (lpCzUnitary_mul_comm _ _ _ _).mul_left
          (lpCzUnitary_mul_comm _ _ _ _) |>.mul_right ((lpCzUnitary_mul_comm _ _ _ _).mul_left
          (lpCzUnitary_mul_comm _ _ _ _))) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, lpCzProd_empty]; exact (Finset.noncommProd_empty _ _).symm
  | insert j S hj ih =>
      have hne : (f j, g j) ≠ (f j, g (j + 1)) := fun h ↦ by have := hg (Prod.mk.inj h).2; omega
      have hnot (q : Λ) : (f j, q) ∉ S.biUnion (fun a ↦ {(f a, g a), (f a, g (a + 1))}) := by
        intro h; rcases Finset.mem_biUnion.mp h with ⟨a, ha, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hj (hf h1 ▸ ha)
      have hnot2 : (f j, g (j + 1)) ∉
          insert (f j, g j) (S.biUnion (fun a ↦ {(f a, g a), (f a, g (a + 1))})) := by
        rw [Finset.mem_insert]; rintro (h | h); · exact hne h.symm
        · exact hnot _ h
      rw [Finset.biUnion_insert, show ({(f j, g j), (f j, g (j + 1))} : Finset (Λ × Λ)) ∪ _ =
          insert (f j, g (j + 1)) (insert (f j, g j)
            (S.biUnion (fun a ↦ {(f a, g a), (f a, g (a + 1))}))) by ext; simp [or_left_comm],
        lpCzProd_insert hnot2, lpCzProd_insert (hnot _), ih, ← mul_assoc]
      exact ((Finset.noncommProd_insert_of_notMem S j
        (fun a ↦ lpCzUnitary (f a) (g (a + 1)) * lpCzUnitary (f a) (g a)) _ hj).trans
        (congrArg _ (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _))).symm

/-- Controlled-$Z$ edges followed by sitewise Hadamard on column `f` (`lpCzHadamard N f g`). -/
noncomputable def lpCzHadamard [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpCzProd (lpShiftCzEdges N f g) * lpHadamardProd ((lpWindow N).image f)
lemma lpCzHadamard_def [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) : lpCzHadamard N f g =
    lpCzProd (lpShiftCzEdges N f g) * lpHadamardProd ((lpWindow N).image f) := by rfl

/-- Uniform finite-window shift-movement unitary from column `f` to column `g`. -/
noncomputable def lpShiftMove [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpCzHadamard N f g * lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) f
lemma lpShiftMove_def [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) : lpShiftMove N f g =
    lpCzProd (lpShiftCzEdges N f g) * lpHadamardProd ((lpWindow N).image f) *
      lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) f := by rfl
lemma lpShiftMove_eq_czHadamard [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) :
    lpShiftMove N f g = lpCzHadamard N f g * lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) f := by rfl

lemma mem_lpShiftCzEdges [DecidableEq Λ] {N : ℕ} {f g : ℤ → Λ} {e : Λ × Λ} :
    e ∈ lpShiftCzEdges N f g ↔ ∃ j ∈ lpWindow N, e = (f j, g j) ∨ e = (f j, g (j + 1)) := by
  simp [lpShiftCzEdges_def]
private lemma lpShiftCzEdges_ne [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ)
    (hfg : ∀ a b, f a ≠ g b) : ∀ e ∈ lpShiftCzEdges N f g, e.1 ≠ e.2 := fun e he ↦ by
  rcases mem_lpShiftCzEdges.mp he with ⟨_, _, rfl | rfl⟩ <;> exact hfg _ _
private lemma lpCxStaircaseXSet_disjoint [DecidableEq Λ] (a b : ℤ) (f : ℤ → Λ)
    {sx : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ k, q ≠ f k) : lpCxStaircaseXSet a b f sx = sx := by
  ext q; rw [lpCxStaircaseXSet, Finset.mem_symmDiff]
  have hnot : q ∉ ((Finset.Icc a b).filter (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)) := by
    intro h; rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
    exact hsxf _ (Finset.mem_filter.mp hj).2 j rfl
  simp [hnot]
private lemma lpCxStaircaseZSet_disjoint [DecidableEq Λ] (a b : ℤ) (f : ℤ → Λ)
    {sz : Finset Λ} (hszf : ∀ q ∈ sz, ∀ k, q ≠ f k) : lpCxStaircaseZSet a b f sz = sz := by
  ext q; rw [lpCxStaircaseZSet, Finset.mem_union, Finset.mem_sdiff]; constructor
  · rintro (⟨h, _⟩ | h); · exact h
    · rcases Finset.mem_image.mp h with ⟨k, hk, _⟩
      have hfm : (Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ h' ↦ hszf _ h' j rfl
      rw [Finset.mem_filter, hfm, Finset.card_empty] at hk; exact absurd hk.2 (by decide)
  · intro h; refine Or.inl ⟨h, fun hm ↦ ?_⟩
    rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; exact hszf _ h k rfl

private lemma lpHadamardProd_conj_window [DecidableEq Λ] (N : ℕ) (f : ℤ → Λ)
    {S₁ S₂ sx sz : Finset Λ} (hS₁ : S₁ ⊆ (lpWindow N).image f)
    (hS₂ : S₂ ⊆ (lpWindow N).image f) (hdisj : Disjoint S₁ S₂)
    (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardProd ((lpWindow N).image f))
      (lpPauliXProdOp (S₁ ∪ sx) * lpPauliZProdOp (S₂ ∪ sz)) =
      lpPauliXProdOp (S₂ ∪ sx) * lpPauliZProdOp (S₁ ∪ sz) := by
  have hf_not (T : Finset Λ) (hT : ∀ q ∈ T, ∀ a, q ≠ f a) {q : Λ}
      (hqW : q ∈ (lpWindow N).image f) : q ∉ T := fun hqT ↦ by
    rcases Finset.mem_image.mp hqW with ⟨a, _, rfl⟩; exact hT _ hqT a rfl
  have h1 : (lpWindow N).image f ∩ (S₁ ∪ sx) ∩ (S₂ ∪ sz) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      rcases Finset.mem_inter.mp hq with ⟨hq1, h2⟩
      rcases Finset.mem_inter.mp hq1 with ⟨hqW, h1⟩
      rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_union.mp h2 with h' | h'
      · exact Finset.disjoint_left.mp hdisj h h'
      · exact hf_not sz hszf hqW h'
      all_goals exact hf_not sx hsxf hqW h
  have hinter : (lpWindow N).image f ∩ symmDiff (S₁ ∪ sx) (S₂ ∪ sz) = S₁ ∪ S₂ := by
    ext q; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union]
    by_cases hW : q ∈ (lpWindow N).image f
    · have := hf_not sx hsxf hW; have := hf_not sz hszf hW
      by_cases hq1 : q ∈ S₁ <;> by_cases hq2 : q ∈ S₂
      · exact absurd hq2 (Finset.disjoint_left.mp hdisj hq1)
      all_goals simp_all
    · have : q ∉ S₁ := fun h ↦ hW (hS₁ h); have : q ∉ S₂ := fun h ↦ hW (hS₂ h); simp_all
  have hswap (A B T : Finset Λ) (hAB : Disjoint A B) (hAT : A ⊆ (lpWindow N).image f)
      (hBT : B ⊆ (lpWindow N).image f) (hT : ∀ q ∈ T, ∀ a, q ≠ f a) :
      symmDiff (A ∪ T) (A ∪ B) = B ∪ T := by
    ext q; simp only [Finset.mem_symmDiff, Finset.mem_union]
    by_cases h1 : q ∈ A <;> by_cases h2 : q ∈ B
    · exact absurd h2 (Finset.disjoint_left.mp hAB h1)
    · simp [h1, h2, fun h ↦ hf_not T hT (hAT h1) h]
    · simp [h1, h2, fun h ↦ hf_not T hT (hBT h2) h]
    · simp [h1, h2]
  rw [conjStarAlgAut_lpHadamardProd, h1, Finset.card_empty, pow_zero, one_smul, hinter,
    hswap S₁ S₂ sx hdisj hS₁ hS₂ hsxf, Finset.union_comm S₁ S₂,
    hswap S₂ S₁ sz hdisj.symm hS₂ hS₁ hszf]

private lemma lpShiftCz_conj [DecidableEq Λ] (N : ℕ) (f g : ℤ → Λ) (hfg : ∀ a b, f a ≠ g b)
    {sx sz : Finset Λ} (hno : ∀ e ∈ lpShiftCzEdges N f g, ¬ (e.1 ∈ sx ∧ e.2 ∈ sx)) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzProd (lpShiftCzEdges N f g)) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp (symmDiff sz (lpSymmDiffFold (lpShiftCzEdges N f g)
        (fun e ↦ symmDiff (if e.1 ∈ sx then {e.2} else ∅)
          (if e.2 ∈ sx then {e.1} else ∅)))) := by
  rw [conjStarAlgAut_lpCzProd _ (lpShiftCzEdges_ne N f g hfg),
    Finset.filter_eq_empty_iff.mpr hno]; simp

private lemma lpSymmDiffFold_eq_pair [DecidableEq Λ] {α : Type*} (S : Finset α)
    (F : α → Finset Λ) (a b : Λ) (w : Λ → α)
    (hw : ∀ {q}, (q = a ∨ q = b) → w q ∈ S ∧ q ∈ F (w q))
    (huniq : ∀ e ∈ S, ∀ {q}, q ∈ F e → e = w q ∧ (q = a ∨ q = b)) :
    lpSymmDiffFold S F = {a, b} := by
  ext q; rw [mem_lpSymmDiffFold_iff]; by_cases hq : q = a ∨ q = b
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr (hw hq),
      fun e he ↦ (huniq e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).1⟩,
      Finset.card_singleton]; simp [hq]
  · rw [Finset.filter_eq_empty_iff.mpr fun e he hqe ↦ hq (huniq e he hqe).2,
      Finset.card_empty]; simp [hq, Nat.not_odd_zero]

lemma conjStarAlgAut_lpShiftCz_disjoint [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hfg : ∀ a b, f a ≠ g b) {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a)
    (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzProd (lpShiftCzEdges N f g)) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp sz := by
  have hed (e : Λ × Λ) (he : e ∈ lpShiftCzEdges N f g) : e.1 ∉ sx ∧ e.2 ∉ sx := by
    rcases mem_lpShiftCzEdges.mp he with ⟨i, _, rfl | rfl⟩ <;>
      exact ⟨fun h ↦ hsxf _ h _ rfl, fun h ↦ hsxg _ h _ rfl⟩
  have hfold : lpSymmDiffFold (lpShiftCzEdges N f g) (fun e ↦ symmDiff
      (if e.1 ∈ sx then {e.2} else ∅) (if e.2 ∈ sx then {e.1} else ∅)) = ∅ := by
    ext q; rw [mem_lpSymmDiffFold_iff, Finset.filter_eq_empty_iff.mpr fun e he hq ↦ by
      rw [Finset.mem_symmDiff] at hq; rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> split_ifs at h with h1 <;>
        [exact (hed e he).1 h1; simp at h; exact (hed e he).2 h1; simp at h], Finset.card_empty]
    simp [Nat.not_odd_zero]
  rw [lpShiftCz_conj N f g hfg (fun e he hm ↦ (hed e he).1 hm.1), hfold, lpSymmDiff_empty_right]

lemma conjStarAlgAut_lpShiftCz_left [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjW : j ∈ lpWindow N)
    {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzProd (lpShiftCzEdges N f g)) (lpPauliXProdOp (insert (f j) sx) * lpPauliZProdOp sz) =
      lpPauliXProdOp (insert (f j) sx) * lpPauliZProdOp (symmDiff sz {g j, g (j + 1)}) := by
  have h2 (e : Λ × Λ) (he : e ∈ lpShiftCzEdges N f g) : e.2 ∉ insert (f j) sx := by
    rcases mem_lpShiftCzEdges.mp he with ⟨i, _, rfl | rfl⟩ <;> exact fun h ↦
      (Finset.mem_insert.mp h).elim (fun h' ↦ hfg j _ h'.symm) (fun h' ↦ hsxg _ h' _ rfl)
  rw [lpShiftCz_conj N f g hfg (fun e he hm ↦ h2 e he hm.2),
    lpSymmDiffFold_eq_pair _ _ (g j) (g (j + 1)) (f j, ·) (fun {q} hq ↦ by
      have hm : (f j, q) ∈ lpShiftCzEdges N f g :=
        mem_lpShiftCzEdges.mpr ⟨j, hjW, by rcases hq with rfl | rfl <;> simp⟩
      exact ⟨hm, by rw [Finset.mem_symmDiff]; simp [h2 (f j, q) hm]⟩) (fun e he q hqe ↦ by
      have hv := h2 e he; rcases mem_lpShiftCzEdges.mp he with ⟨i, _, rfl | rfl⟩ <;>
        by_cases h1 : f i ∈ insert (f j) sx
      · obtain rfl : q = _ := by simpa [h1, hv, Finset.mem_symmDiff] using hqe
        obtain rfl : i = j := hf ((Finset.mem_insert.mp h1).elim id fun h' ↦
          absurd h' (fun h'' ↦ hsxf _ h'' i rfl)); exact ⟨rfl, Or.inl rfl⟩
      · simp [h1, hv] at hqe
      · obtain rfl : q = _ := by simpa [h1, hv, Finset.mem_symmDiff] using hqe
        obtain rfl : i = j := hf ((Finset.mem_insert.mp h1).elim id fun h' ↦
          absurd h' (fun h'' ↦ hsxf _ h'' i rfl)); exact ⟨rfl, Or.inr rfl⟩
      · simp [h1, hv] at hqe)]

lemma conjStarAlgAut_lpShiftCz_right [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjW : j ∈ lpWindow N)
    (hjmW : j - 1 ∈ lpWindow N) {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a)
    (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzProd (lpShiftCzEdges N f g)) (lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp sz) =
      lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp (symmDiff sz {f j, f (j - 1)}) := by
  have hsxf' : ∀ q ∈ insert (g j) sx, ∀ a, q ≠ f a := fun q hq a ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ (hfg a j).symm) (fun h ↦ hsxf q h a)
  have h1 (e : Λ × Λ) (he : e ∈ lpShiftCzEdges N f g) : e.1 ∉ insert (g j) sx := by
    rcases mem_lpShiftCzEdges.mp he with ⟨i, _, rfl | rfl⟩ <;> exact fun h ↦ hsxf' _ h i rfl
  rw [lpShiftCz_conj N f g hfg (fun e he hm ↦ h1 e he hm.1),
    lpSymmDiffFold_eq_pair _ _ (f j) (f (j - 1)) (·, g j) (fun {q} hq ↦ by
      have hm : (q, g j) ∈ lpShiftCzEdges N f g := mem_lpShiftCzEdges.mpr (by
        rcases hq with rfl | rfl <;> [exact ⟨j, hjW, by simp⟩; exact ⟨j - 1, hjmW, by simp⟩])
      have hu : q ∉ insert (g j) sx := by rcases hq with rfl | rfl <;> exact fun h ↦ hsxf' _ h _ rfl
      exact ⟨hm, by rw [Finset.mem_symmDiff]; simp [hu]⟩) (fun e he q hqe ↦ by
      have hu := h1 e he; rcases mem_lpShiftCzEdges.mp he with ⟨i, _, rfl | rfl⟩
      · by_cases h2 : g i ∈ insert (g j) sx
        · obtain rfl : q = f i := by simpa [hu, h2, Finset.mem_symmDiff] using hqe
          obtain rfl : i = j := hg ((Finset.mem_insert.mp h2).elim id fun h' ↦
            absurd h' (fun h'' ↦ hsxg _ h'' i rfl)); exact ⟨rfl, Or.inl rfl⟩
        · simp [hu, h2] at hqe
      · by_cases h2 : g (i + 1) ∈ insert (g j) sx
        · obtain rfl : q = f i := by simpa [hu, h2, Finset.mem_symmDiff] using hqe
          have hij : i = j - 1 := by
            have := hg ((Finset.mem_insert.mp h2).elim id fun h' ↦
              absurd h' (fun h'' ↦ hsxg _ h'' (i + 1) rfl)); omega
          subst hij; exact ⟨congrArg (f (j - 1), ·) (congrArg g (by omega)), Or.inr rfl⟩
        · simp [hu, h2] at hqe)]

lemma conjStarAlgAut_lpCzHadamard_disjoint [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hfg : ∀ a b, f a ≠ g b) {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a)
    (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a) (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzHadamard N f g) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp sz := by
  rw [lpCzHadamard_def, lpConj_mul]; have hH := lpHadamardProd_conj_window N f (S₁ := ∅) (S₂ := ∅)
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) hsxf hszf
  simp only [Finset.empty_union] at hH; rw [hH, conjStarAlgAut_lpShiftCz_disjoint f g hfg hsxf hsxg]

lemma conjStarAlgAut_lpCzHadamard_z [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjW : j ∈ lpWindow N)
    {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzHadamard N f g) (lpPauliXProdOp sx * lpPauliZProdOp (insert (f j) sz)) =
      lpPauliXProdOp (insert (f j) sx) * lpPauliZProdOp (symmDiff sz {g j, g (j + 1)}) := by
  rw [lpCzHadamard_def, lpConj_mul]
  have hH := lpHadamardProd_conj_window N f (S₁ := ∅) (S₂ := ({j} : Finset ℤ).image f)
    (Finset.empty_subset _) (Finset.image_subset_image (Finset.singleton_subset_iff.mpr hjW))
    (Finset.disjoint_empty_left _) hsxf hszf
  simp only [Finset.image_singleton, Finset.empty_union, Finset.singleton_union] at hH
  rw [hH, conjStarAlgAut_lpShiftCz_left f g hf hfg hjW hsxf hsxg]

lemma conjStarAlgAut_lpCzHadamard_targetX [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjW : j ∈ lpWindow N)
    (hjmW : j - 1 ∈ lpWindow N) {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a)
    (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a) (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzHadamard N f g) (lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp sz) =
      lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp (symmDiff sz {f j, f (j - 1)}) := by
  have hsxf' : ∀ q ∈ insert (g j) sx, ∀ a, q ≠ f a := fun q hq a ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ (hfg a j).symm) (fun h ↦ hsxf q h a)
  rw [lpCzHadamard_def, lpConj_mul]
  have hH := lpHadamardProd_conj_window N f (S₁ := ∅) (S₂ := ∅) (Finset.empty_subset _)
    (Finset.empty_subset _) (Finset.disjoint_empty_left _) hsxf' hszf
  simp only [Finset.empty_union] at hH
  rw [hH, conjStarAlgAut_lpShiftCz_right f g hg hfg hjW hjmW hsxf hsxg]

lemma conjStarAlgAut_lpShiftMove_disjoint [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {sx sz : Finset Λ}
    (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpShiftMove N f g) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp sz := by
  rw [lpShiftMove_eq_czHadamard, lpConj_mul, conjStarAlgAut_lpCxStaircase f hf.injOn,
    lpCxStaircaseXSet_disjoint _ _ f hsxf, lpCxStaircaseZSet_disjoint _ _ f hszf,
    conjStarAlgAut_lpCzHadamard_disjoint f g hfg hsxf hsxg hszf]

lemma conjStarAlgAut_lpShiftMove_zPair [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjN : j.natAbs + 2 ≤ N)
    {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpShiftMove N f g) (lpPauliXProdOp sx * lpPauliZProdOp ({f j, f (j + 1)} ∪ sz)) =
      lpPauliXProdOp (insert (f j) sx) * lpPauliZProdOp (symmDiff sz {g j, g (j + 1)}) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [lpShiftMove_eq_czHadamard, lpConj_mul, conjStarAlgAut_lpCxStaircase f hf.injOn,
    lpCxStaircaseXSet_disjoint _ _ f hsxf]
  have hz : lpCxStaircaseZSet (-(N : ℤ) + 1) (N : ℤ) f ({f j, f (j + 1)} ∪ sz) =
      insert (f j) sz := by
    ext q; by_cases hmem : ∃ k ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ), f k = q
    · rcases hmem with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk
      rw [mem_lpCxStaircaseZSet_of_mem f hf.injOn _ hk.1 hk.2]
      have hsub : (Finset.Icc (-(N : ℤ) + 1 - 1) k).filter (fun i ↦ f i ∈ {f j, f (j + 1)} ∪ sz) =
          (Finset.Icc (-(N : ℤ)) k).filter (fun i ↦ i = j ∨ i = j + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        refine and_congr (by omega) ⟨fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ Or.inl (hf h))
          (fun h ↦ Or.inr (hf h))) (fun h ↦ absurd h (fun h' ↦ hszf _ h' i rfl)),
          fun h ↦ Or.inl (h.elim (fun h ↦ Or.inl (congrArg f h))
            (fun h ↦ Or.inr (congrArg f h)))⟩
      rw [hsub]; have hsz : f k ∉ sz := fun h ↦ hszf _ h k rfl
      simp only [Finset.mem_insert, hf.eq_iff, hsz, or_false]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [Finset.filter_eq_empty_iff.mpr fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega,
          Finset.card_empty]; simp [Nat.not_odd_zero, show k ≠ j by omega]
      · rw [show (Finset.Icc (-(N : ℤ)) k).filter (fun i ↦ i = k ∨ i = k + 1) = {k} by
          ext i; simp [Finset.mem_Icc]; omega, Finset.card_singleton]; simp
      · rw [show (Finset.Icc (-(N : ℤ)) k).filter (fun i ↦ i = j ∨ i = j + 1) = {j, j + 1} by
          ext i; simp [Finset.mem_Icc]; omega, Finset.card_pair (by omega : j ≠ j + 1)]
        simp [show k ≠ j by omega]
    · push Not at hmem; rw [mem_lpCxStaircaseZSet_of_notMem f _ hmem]
      simp [show q ≠ f j from fun h ↦ hmem j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h.symm,
        show q ≠ f (j + 1) from
          fun h ↦ hmem (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h.symm]
  rw [hz, conjStarAlgAut_lpCzHadamard_z f g hf hfg hjW hsxf hsxg hszf]

lemma conjStarAlgAut_lpShiftMove_x [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {j : ℤ} (hjN : j.natAbs + 2 ≤ N)
    {sx sz : Finset Λ} (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpShiftMove N f g) (lpPauliXProdOp (insert (f j) sx) * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp (symmDiff {f j, f (j - 1)} sz) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hjmW : j - 1 ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [lpShiftMove_eq_czHadamard, lpConj_mul, conjStarAlgAut_lpCxStaircase f hf.injOn,
    lpCxStaircaseZSet_disjoint _ _ f hszf]
  have hx : lpCxStaircaseXSet (-(N : ℤ) + 1) (N : ℤ) f (insert (f j) sx) =
      {f j, f (j - 1)} ∪ sx := by
    rw [lpCxStaircaseXSet, show (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)).filter
        (fun i ↦ f i ∈ insert (f j) sx) = {j} by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, hf.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h' ↦ absurd h' (fun h'' ↦ hsxf _ h'' i rfl)),
        fun h ↦ h ▸ ⟨⟨by omega, by omega⟩, Or.inl rfl⟩⟩, Finset.image_singleton]
    have hne : f (j - 1) ≠ f j := fun h ↦ by have := hf h; omega
    have hnot : f (j - 1) ∉ sx := fun h ↦ hsxf _ h (j - 1) rfl
    ext q; by_cases h1 : q = f j <;> by_cases h2 : q = f (j - 1) <;>
      simp [Finset.mem_symmDiff, h1, h2, hne, hne.symm, hnot]
  rw [lpCzHadamard_def, lpConj_mul]
  have hH := lpHadamardProd_conj_window N f (S₁ := ({j, j - 1} : Finset ℤ).image f) (S₂ := ∅)
    (Finset.image_subset_image fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption)
    (Finset.empty_subset _) (Finset.disjoint_empty_right _) hsxf hszf
  simp only [Finset.image_insert, Finset.image_singleton, Finset.empty_union] at hH
  rw [hx, hH, conjStarAlgAut_lpShiftCz_disjoint f g hfg hsxf hsxg]
  have hnf1 : f j ∉ sz := fun h ↦ hszf _ h j rfl
  have hnf2 : f (j - 1) ∉ sz := fun h ↦ hszf _ h (j - 1) rfl
  congr 2; ext q; by_cases h1 : q = f j <;> by_cases h2 : q = f (j - 1) <;>
    simp [Finset.mem_symmDiff, h1, h2, hnf1, hnf2]

lemma conjStarAlgAut_lpShiftMove_targetX [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b)
    {j : ℤ} (hjN : j.natAbs + 2 ≤ N) {sx sz : Finset Λ}
    (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpShiftMove N f g) (lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp sz) =
      lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp (symmDiff sz {f j, f (j - 1)}) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hjmW : j - 1 ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hsxf' : ∀ q ∈ insert (g j) sx, ∀ a, q ≠ f a := fun q hq a ↦
    (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ (hfg a j).symm) (fun h ↦ hsxf q h a)
  rw [lpShiftMove_eq_czHadamard, lpConj_mul, conjStarAlgAut_lpCxStaircase f hf.injOn,
    lpCxStaircaseXSet_disjoint _ _ f hsxf', lpCxStaircaseZSet_disjoint _ _ f hszf,
    conjStarAlgAut_lpCzHadamard_targetX f g hg hfg hjW hjmW hsxf hsxg hszf]

lemma conjStarAlgAut_lpShiftMove_bothX [DecidableEq Λ] {N : ℕ} (f g : ℤ → Λ)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b)
    {j : ℤ} (hjN : j.natAbs + 2 ≤ N) {sx sz : Finset Λ}
    (hsxf : ∀ q ∈ sx, ∀ a, q ≠ f a) (hsxg : ∀ q ∈ sx, ∀ a, q ≠ g a)
    (hszf : ∀ q ∈ sz, ∀ a, q ≠ f a) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpShiftMove N f g) (lpPauliXProdOp (insert (f j) (insert (g j) sx)) *
        lpPauliZProdOp sz) = lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp sz := by
  have hnot : f j ∉ insert (g j) sx := fun h ↦
    (Finset.mem_insert.mp h).elim (hfg j j) (fun h' ↦ hsxf _ h' j rfl)
  have hsplit : lpPauliXProdOp (insert (f j) (insert (g j) sx)) * lpPauliZProdOp sz =
      (lpPauliXProdOp {f j} * lpPauliZProdOp ∅) *
        (lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp sz) := by
    rw [lpPauliZProdOp_empty, mul_one, ← mul_assoc, lpPauliXProdOp_mul,
      show symmDiff ({f j} : Finset Λ) (insert (g j) sx) = insert (f j) (insert (g j) sx) by
        ext q; by_cases hq : q = f j <;> simp [Finset.mem_symmDiff, hq, hnot]]
  have h1 := conjStarAlgAut_lpShiftMove_x f g hf hfg hjN (sx := ∅) (sz := ∅)
    (by simp) (by simp) (by simp)
  rw [show insert (f j) (∅ : Finset Λ) = {f j} by ext; simp, lpPauliXProdOp_empty, one_mul,
    lpSymmDiff_empty_right] at h1
  have h2 := conjStarAlgAut_lpShiftMove_targetX f g hf hg hfg hjN hsxf hsxg hszf
  have hinter : (insert (g j) sx) ∩ {f j, f (j - 1)} = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
      rcases hq1 with rfl | hq1 <;> rcases hq2 with h | h <;>
        [exact hfg j j h.symm; exact hfg (j - 1) j h.symm; exact hsxf _ hq1 j h;
         exact hsxf _ hq1 (j - 1) h]
  have hcomm : lpPauliZProdOp {f j, f (j - 1)} * lpPauliXProdOp (insert (g j) sx) =
      lpPauliXProdOp (insert (g j) sx) * lpPauliZProdOp {f j, f (j - 1)} := by
    simpa [hinter] using lpPauliZProdOp_mul_lpPauliXProdOp (insert (g j) sx) {f j, f (j - 1)}
  rw [hsplit, map_mul, h1, h2, ← mul_assoc (lpPauliZProdOp {f j, f (j - 1)}), hcomm, mul_assoc,
    lpPauliZProdOp_mul, symmDiff_comm sz, symmDiff_symmDiff_cancel_left]

end GenericLpCliffordCalculus

end Papers.arxiv_2512_21436
