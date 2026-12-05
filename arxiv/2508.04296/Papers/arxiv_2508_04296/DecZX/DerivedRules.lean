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

public import Papers.arxiv_2508_04296.DecZX.Soundness

/-!
# Derived Syntactic Rewrite Rules of the Decohered ZX-Calculus

This module establishes the syntactic rewrite toolkit (`DecZX.DiagramEq`) used throughout
Section 5 (`MatrixArrows`, `Fourier`, `Affine`, `NormalForm`): cast/scalar/permutation laws,
derived spider flexsymmetry identities, the coin rule, reverse and effect forms of Rule `M`,
`π`-copy and `π`-push rules, spider parameter extraction, and bialgebra/associativity lemmas.

## Main results

- Cast, identity, and scalar algebra: `DecZX.DiagramEq.idDiag_one`,
  `DecZX.DiagramEq.idDiag_add`, `DecZX.DiagramEq.scaleDiag_one`,
  `DecZX.DiagramEq.scaleDiag_mul`, `DecZX.DiagramEq.scaleDiag_seq_left`,
  `DecZX.DiagramEq.scaleDiag_seq_right`, `DecZX.DiagramEq.scaleDiag_par_left`,
  `DecZX.DiagramEq.scaleDiag_par_right`.
- Derived spider rules: `DecZX.DiagramEq.gSpider_zero_two_one`,
  `DecZX.DiagramEq.gSpider_two_zero_one`, `DecZX.DiagramEq.rSpider_zero_two_zero`,
  `DecZX.DiagramEq.rSpider_two_zero_zero`, `DecZX.DiagramEq.coin_rule`,
  `DecZX.DiagramEq.rule_m_rev`, `DecZX.DiagramEq.rule_m_effect`,
  `DecZX.DiagramEq.pi_gSpider_state`, `DecZX.DiagramEq.pi_gSpider_effect`,
  `DecZX.DiagramEq.pi_gSpider_copy`, `DecZX.DiagramEq.pi_rSpider_self`.
- Parameter extraction and monoid/comonoid laws: `DecZX.DiagramEq.gSpider_extract_param`,
  `DecZX.DiagramEq.rSpider_extract_param`, `DecZX.DiagramEq.gSpider_copy_fuse_effects`,
  `DecZX.DiagramEq.gSpider_copy_erase_right`, `DecZX.DiagramEq.gSpider_copy_erase_left`,
  `DecZX.DiagramEq.rSpider_xor_zero_right`, `DecZX.DiagramEq.rSpider_xor_zero_left`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

/-- Scoped notation `D₁ ≋ D₂` for syntactic equality `DecZX.DiagramEq D₁ D₂`. -/
scoped infix:50 " ≋ " => Papers.arxiv_2508_04296.DecZX.DiagramEq

/-- Scoped transitivity instance enabling `calc` chains with `≋`. -/
scoped instance instTransDiagramEq {n m : ℕ} :
    Trans (@DiagramEq n m) (@DiagramEq n m) (@DiagramEq n m) where
  trans := DiagramEq.trans

namespace DiagramEq

theorem castDiag_rfl {n m : ℕ} (D : DecZX n m) : castDiag rfl rfl D = D := rfl

theorem castDiag_cong {n m n' m' : ℕ} (hn : n = n') (hm : m = m') {D₁ D₂ : DecZX n m}
    (h : D₁ ≋ D₂) : castDiag hn hm D₁ ≋ castDiag hn hm D₂ := by
  subst hn; subst hm; exact h

theorem castDiag_comp {n m n' m' n'' m'' : ℕ} (hn₁ : n = n') (hm₁ : m = m')
    (hn₂ : n' = n'') (hm₂ : m' = m'') (D : DecZX n m) :
    castDiag hn₂ hm₂ (castDiag hn₁ hm₁ D) = castDiag (hn₁.trans hn₂) (hm₁.trans hm₂) D := by
  subst hn₁; subst hm₁; subst hn₂; subst hm₂; rfl

theorem castDiag_seq {n k m n' k' m' : ℕ} (hn : n = n') (hk : k = k') (hm : m = m')
    (A : DecZX n k) (B : DecZX k m) :
    castDiag hn hm (seq A B) = seq (castDiag hn hk A) (castDiag hk hm B) := by
  subst hn; subst hk; subst hm; rfl

theorem castDiag_par {n₁ m₁ n₂ m₂ n₁' m₁' n₂' m₂' : ℕ}
    (hn₁ : n₁ = n₁') (hm₁ : m₁ = m₁') (hn₂ : n₂ = n₂') (hm₂ : m₂ = m₂')
    (A : DecZX n₁ m₁) (B : DecZX n₂ m₂) :
    castDiag (congrArg₂ (· + ·) hn₁ hn₂) (congrArg₂ (· + ·) hm₁ hm₂) (par A B) =
      par (castDiag hn₁ hm₁ A) (castDiag hn₂ hm₂ B) := by
  subst hn₁; subst hm₁; subst hn₂; subst hm₂; rfl

theorem castDiag_idDiag {a b c d : ℕ} (ha : a = b) (hb : a = c) (hd : d = a) :
    castDiag ha hb (idDiag a) = castDiag (hd.trans ha) (hd.trans hb) (idDiag d) := by
  subst hd; rfl

theorem seq_castDiag_id_right {n m k l : ℕ} (D : DecZX n m) (h1 : k = m) (h2 : k = l) :
    seq D (castDiag h1 h2 (idDiag k)) = castDiag rfl (h1.symm.trans h2) (seq D (idDiag m)) := by
  subst h1; subst h2; rfl

theorem seq_castDiag_id_left {n m k l : ℕ} (D : DecZX n m) (h1 : k = l) (h2 : k = n) :
    seq (castDiag h1 h2 (idDiag k)) D = castDiag (h2.symm.trans h1) rfl (seq (idDiag n) D) := by
  subst h1; subst h2; rfl

theorem idDiag_one : idDiag 1 ≋ wire := by
  change castDiag (Nat.zero_add 1) (Nat.zero_add 1) (par empty wire) ≋ wire
  exact par_empty_left wire

theorem seq_wire_left {m : ℕ} (D : DecZX 1 m) : seq wire D ≋ D :=
  trans (seq_cong (symm idDiag_one) (refl D)) (seq_id_left D)

theorem seq_wire_right {n : ℕ} (D : DecZX n 1) : seq D wire ≋ D :=
  trans (seq_cong (refl D) (symm idDiag_one)) (seq_id_right D)

theorem idDiag_add (n m : ℕ) : par (idDiag n) (idDiag m) ≋ idDiag (n + m) := by
  have h1 : permDiag (sumPerm (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin m))) =
      permDiag (1 : Equiv.Perm (Fin (n + m))) := by
    congr 1; ext i
    by_cases hi : i.val < n
    · have heq : i = Fin.castAdd m ⟨i.val, hi⟩ := Fin.ext rfl
      rw [heq, sumPerm_castAdd]; rfl
    · have heq : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq, sumPerm_natAdd]; rfl
  calc par (idDiag n) (idDiag m)
      ≋ par (permDiag 1) (permDiag 1) := par_cong (symm (perm_id n)) (symm (perm_id m))
    _ ≋ permDiag (sumPerm 1 1) := perm_par 1 1
    _ = permDiag 1 := h1
    _ ≋ idDiag (n + m) := perm_id (n + m)

theorem par_wire_wire : par wire wire ≋ idDiag 2 := by
  calc par wire wire
      ≋ par (idDiag 1) (idDiag 1) := par_cong (symm idDiag_one) (symm idDiag_one)
    _ ≋ idDiag 2 := idDiag_add 1 1

theorem permDiag_inv_left {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    seq (permDiag σ.symm) (permDiag σ) ≋ idDiag n := by
  calc seq (permDiag σ.symm) (permDiag σ)
      ≋ permDiag (σ * σ.symm) := perm_comp σ.symm σ
    _ = permDiag 1 := by congr 1; exact mul_inv_cancel σ
    _ ≋ idDiag n := perm_id n

theorem permDiag_inv_right {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    seq (permDiag σ) (permDiag σ.symm) ≋ idDiag n := by
  calc seq (permDiag σ) (permDiag σ.symm)
      ≋ permDiag (σ.symm * σ) := perm_comp σ σ.symm
    _ = permDiag 1 := by congr 1; exact inv_mul_cancel σ
    _ ≋ idDiag n := perm_id n

theorem scaleDiag_cong {n m : ℕ} (s : ℝ≥0) {D₁ D₂ : DecZX n m} (h : D₁ ≋ D₂) :
    scaleDiag s D₁ ≋ scaleDiag s D₂ :=
  castDiag_cong _ _ (par_cong (refl (scalar s)) h)

theorem scaleDiag_one {n m : ℕ} (D : DecZX n m) : scaleDiag 1 D ≋ D :=
  trans (castDiag_cong _ _ (par_cong scalar_one (refl D))) (par_empty_left D)

theorem scaleDiag_mul {n m : ℕ} (s t : ℝ≥0) (D : DecZX n m) :
    scaleDiag s (scaleDiag t D) ≋ scaleDiag (s * t) D := by
  rw [scaleDiag_eq_par, scaleDiag_eq_par, scaleDiag_eq_par]
  have h1 : castDiag (Nat.zero_add n) (Nat.zero_add m)
      (par (scalar s) (castDiag (Nat.zero_add n) (Nat.zero_add m) (par (scalar t) D))) =
      castDiag (by omega : 0 + (0 + n) = n) (by omega : 0 + (0 + m) = m)
        (par (scalar s) (par (scalar t) D)) := by
    have h := castDiag_par (rfl : 0 = 0) (rfl : 0 = 0) (Nat.zero_add n) (Nat.zero_add m)
      (scalar s) (par (scalar t) D)
    simp only [castDiag_rfl] at h
    rw [← h, castDiag_comp]
  rw [h1]
  have h3 := castDiag_cong (by omega : 0 + (0 + n) = n) (by omega : 0 + (0 + m) = m)
    (symm (par_assoc (scalar s) (scalar t) D))
  rw [castDiag_comp] at h3
  have h4 : castDiag (by omega : (0 + 0) + n = n) (by omega : (0 + 0) + m = m)
      (par (par (scalar s) (scalar t)) D) =
      castDiag (Nat.zero_add n) (Nat.zero_add m)
        (par (castDiag (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0)
          (par (scalar s) (scalar t))) D) := rfl
  rw [h4] at h3
  exact trans h3 (castDiag_cong _ _ (par_cong (scalar_par s t) (refl D)))

theorem scaleDiag_seq_left {n k m : ℕ} (s : ℝ≥0) (A : DecZX n k) (B : DecZX k m) :
    seq (scaleDiag s A) B ≋ scaleDiag s (seq A B) := by
  have hB : B ≋ castDiag (Nat.zero_add k) (Nat.zero_add m) (par empty B) :=
    symm (par_empty_left B)
  have hseq : seq (scaleDiag s A) (castDiag (Nat.zero_add k) (Nat.zero_add m) (par empty B)) =
      castDiag (Nat.zero_add n) (Nat.zero_add m) (seq (par (scalar s) A) (par empty B)) := by
    rw [scaleDiag_eq_par, castDiag_seq (Nat.zero_add n) (Nat.zero_add k) (Nat.zero_add m)]
  calc seq (scaleDiag s A) B
      ≋ seq (scaleDiag s A) (castDiag (Nat.zero_add k) (Nat.zero_add m) (par empty B)) :=
        seq_cong (refl _) hB
    _ = castDiag (Nat.zero_add n) (Nat.zero_add m) (seq (par (scalar s) A) (par empty B)) := hseq
    _ ≋ castDiag (Nat.zero_add n) (Nat.zero_add m) (par (seq (scalar s) empty) (seq A B)) :=
        castDiag_cong _ _ (interchange (scalar s) A empty B)
    _ ≋ castDiag (Nat.zero_add n) (Nat.zero_add m) (par (scalar s) (seq A B)) :=
        castDiag_cong _ _ (par_cong (seq_id_right (scalar s)) (refl _))

theorem scaleDiag_seq_right {n k m : ℕ} (s : ℝ≥0) (A : DecZX n k) (B : DecZX k m) :
    seq A (scaleDiag s B) ≋ scaleDiag s (seq A B) := by
  have hA : A ≋ castDiag (Nat.zero_add n) (Nat.zero_add k) (par empty A) :=
    symm (par_empty_left A)
  have hseq : seq (castDiag (Nat.zero_add n) (Nat.zero_add k) (par empty A)) (scaleDiag s B) =
      castDiag (Nat.zero_add n) (Nat.zero_add m) (seq (par empty A) (par (scalar s) B)) := by
    rw [scaleDiag_eq_par, castDiag_seq (Nat.zero_add n) (Nat.zero_add k) (Nat.zero_add m)]
  calc seq A (scaleDiag s B)
      ≋ seq (castDiag (Nat.zero_add n) (Nat.zero_add k) (par empty A)) (scaleDiag s B) :=
        seq_cong hA (refl _)
    _ = castDiag (Nat.zero_add n) (Nat.zero_add m) (seq (par empty A) (par (scalar s) B)) := hseq
    _ ≋ castDiag (Nat.zero_add n) (Nat.zero_add m) (par (seq empty (scalar s)) (seq A B)) :=
        castDiag_cong _ _ (interchange empty A (scalar s) B)
    _ ≋ castDiag (Nat.zero_add n) (Nat.zero_add m) (par (scalar s) (seq A B)) :=
        castDiag_cong _ _ (par_cong (seq_id_left (scalar s)) (refl _))

theorem scaleDiag_par_left {n₁ m₁ n₂ m₂ : ℕ} (s : ℝ≥0)
    (A : DecZX n₁ m₁) (B : DecZX n₂ m₂) :
    par (scaleDiag s A) B ≋ scaleDiag s (par A B) := by
  rw [scaleDiag_eq_par, scaleDiag_eq_par]
  have h1 : par (castDiag (Nat.zero_add n₁) (Nat.zero_add m₁) (par (scalar s) A)) B =
      castDiag (by omega : (0 + n₁) + n₂ = n₁ + n₂) (by omega : (0 + m₁) + m₂ = m₁ + m₂)
        (par (par (scalar s) A) B) := by
    have h := castDiag_par (Nat.zero_add n₁) (Nat.zero_add m₁) (rfl : n₂ = n₂) (rfl : m₂ = m₂)
      (par (scalar s) A) B
    exact h.symm
  rw [h1]
  have h2 := castDiag_cong (Nat.zero_add (n₁ + n₂)) (Nat.zero_add (m₁ + m₂))
    (par_assoc (scalar s) A B)
  rw [castDiag_comp] at h2
  exact h2

theorem swapBlock_zero_left (n : ℕ) :
    swapBlock 0 n ≋ castDiag (Nat.zero_add n).symm (Nat.add_zero n).symm (idDiag n) := by
  have hperm : swapBlockPerm 0 n = 1 := by
    ext i
    rw [swapBlockPerm_val]
    simp
  have h1 : swapBlock 0 n =
      castDiag rfl (Nat.add_comm 0 n) (permDiag (1 : Equiv.Perm (Fin (0 + n)))) := by
    rw [swapBlock_eq_permDiag, hperm]
  rw [h1]
  have h2 := castDiag_cong (rfl : 0 + n = 0 + n) (Nat.add_comm 0 n) (perm_id (0 + n))
  have hid : castDiag (rfl : 0 + n = 0 + n) (Nat.add_comm 0 n) (idDiag (0 + n)) =
      castDiag (Nat.zero_add n).symm (Nat.add_zero n).symm (idDiag n) :=
    castDiag_idDiag (a := 0 + n) (d := n) rfl (Nat.add_comm 0 n) (Nat.zero_add n).symm
  rw [hid] at h2; exact h2

theorem swapBlock_zero_right (n : ℕ) :
    swapBlock n 0 ≋ castDiag (Nat.add_zero n).symm (Nat.zero_add n).symm (idDiag n) := by
  have hperm : swapBlockPerm n 0 = 1 := by
    ext i
    rw [swapBlockPerm_val]
    have hi : i.val < n := i.isLt
    simp [hi]
  have h1 : swapBlock n 0 =
      castDiag rfl (Nat.add_comm n 0) (permDiag (1 : Equiv.Perm (Fin (n + 0)))) := by
    rw [swapBlock_eq_permDiag, hperm]
  rw [h1]
  have h2 := castDiag_cong (rfl : n + 0 = n + 0) (Nat.add_comm n 0) (perm_id (n + 0))
  have hid : castDiag (rfl : n + 0 = n + 0) (Nat.add_comm n 0) (idDiag (n + 0)) =
      castDiag (Nat.add_zero n).symm (Nat.zero_add n).symm (idDiag n) :=
    castDiag_idDiag (a := n + 0) (d := n) rfl (Nat.add_comm n 0) (Nat.add_zero n).symm
  rw [hid] at h2; exact h2

theorem swapBlock_one_one : swapBlock 1 1 ≋ swap := by
  have hp : swapBlockPerm 1 1 = Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> decide
  rw [swapBlock_eq_permDiag, hp]; exact perm_swap

theorem swapBlock_self (n m : ℕ) :
    seq (swapBlock n m) (swapBlock m n) ≋ idDiag (n + m) := by
  have hgen : ∀ (k : ℕ) (h : n + m = k) (σ : Equiv.Perm (Fin (n + m))) (τ : Equiv.Perm (Fin k)),
      (∀ i, (finCongr h.symm (τ (finCongr h (σ i)))) = i) →
      seq (castDiag rfl h (permDiag σ)) (castDiag rfl h.symm (permDiag τ)) ≋ idDiag (n + m) := by
    intro k h σ τ hinv
    subst h
    have hmul : τ * σ = 1 := by
      ext i
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using congrArg Fin.val (hinv i)
    calc seq (permDiag σ) (permDiag τ)
        ≋ permDiag (τ * σ) := perm_comp σ τ
      _ = permDiag 1 := by rw [hmul]
      _ ≋ idDiag (n + m) := perm_id (n + m)
  apply hgen (m + n) (Nat.add_comm n m) (swapBlockPerm n m) (swapBlockPerm m n)
  intro i
  ext
  simp only [finCongr_apply, Fin.val_cast, swapBlockPerm_val]
  by_cases hi : i.val < n
  · have h2 : ¬ (i.val + m < m) := by omega
    simp only [hi, ↓reduceIte, h2]
    omega
  · have h2 : i.val - n < m := by omega
    simp only [hi, ↓reduceIte, h2]
    omega

theorem par_scalar_comm {n m : ℕ} (s : ℝ≥0) (D : DecZX n m) :
    castDiag (Nat.add_zero n) (Nat.add_zero m) (par D (scalar s)) ≋ scaleDiag s D := by
  have hnat := perm_nat_par D (scalar s)
  have hsw1 := swapBlock_zero_right n
  have hsw2 := swapBlock_zero_right m
  have hleft : seq (par D (scalar s)) (swapBlock m 0) ≋
      castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm
        (castDiag (Nat.add_zero n) (Nat.add_zero m) (par D (scalar s))) := by
    have h1 := seq_cong (refl (par D (scalar s))) hsw2
    rw [seq_castDiag_id_right] at h1
    have h3 := trans h1 (castDiag_cong _ _ (seq_id_right _))
    have h4 : castDiag (rfl : n + 0 = n + 0)
        ((Nat.add_zero m).symm.symm.trans (Nat.zero_add m).symm) (par D (scalar s)) =
        castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm
          (castDiag (Nat.add_zero n) (Nat.add_zero m) (par D (scalar s))) := by
      rw [castDiag_comp]
    rw [h4] at h3; exact h3
  have hright : seq (swapBlock n 0) (par (scalar s) D) ≋
      castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm (scaleDiag s D) := by
    have h1 := seq_cong hsw1 (refl (par (scalar s) D))
    rw [seq_castDiag_id_left] at h1
    have h3 := trans h1 (castDiag_cong _ _ (seq_id_left _))
    have h4 : castDiag ((Nat.zero_add n).symm.symm.trans (Nat.add_zero n).symm)
        (rfl : 0 + m = 0 + m) (par (scalar s) D) =
        castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm (scaleDiag s D) := by
      rw [scaleDiag_eq_par, castDiag_comp]
    rw [h4] at h3; exact h3
  have hfin := castDiag_cong (Nat.add_zero n) (Nat.zero_add m)
    (trans (symm hleft) (trans hnat hright))
  have hL : castDiag (Nat.add_zero n) (Nat.zero_add m)
      (castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm
        (castDiag (Nat.add_zero n) (Nat.add_zero m) (par D (scalar s)))) =
      castDiag (Nat.add_zero n) (Nat.add_zero m) (par D (scalar s)) := by
    rw [castDiag_comp]; rfl
  have hR : castDiag (Nat.add_zero n) (Nat.zero_add m)
      (castDiag (Nat.add_zero n).symm (Nat.zero_add m).symm (scaleDiag s D)) =
      scaleDiag s D := by
    rw [castDiag_comp]; rfl
  rw [hL, hR] at hfin
  exact hfin

theorem scaleDiag_par_right {n₁ m₁ n₂ m₂ : ℕ} (s : ℝ≥0)
    (A : DecZX n₁ m₁) (B : DecZX n₂ m₂) :
    par A (scaleDiag s B) ≋ scaleDiag s (par A B) := by
  have h1 := par_cong (refl A) (symm (par_scalar_comm s B))
  have hcast : par A (castDiag (Nat.add_zero n₂) (Nat.add_zero m₂) (par B (scalar s))) =
      castDiag (by omega : n₁ + (n₂ + 0) = n₁ + n₂) (by omega : m₁ + (m₂ + 0) = m₁ + m₂)
        (par A (par B (scalar s))) := by
    have h := castDiag_par (rfl : n₁ = n₁) (rfl : m₁ = m₁) (Nat.add_zero n₂) (Nat.add_zero m₂)
      A (par B (scalar s))
    exact h.symm
  rw [hcast] at h1
  have h2 := castDiag_cong (by omega : n₁ + (n₂ + 0) = n₁ + n₂)
    (by omega : m₁ + (m₂ + 0) = m₁ + m₂) (symm (par_assoc A B (scalar s)))
  rw [castDiag_comp] at h2
  exact trans (trans h1 h2) (par_scalar_comm s (par A B))

theorem scaleDiag_cast {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (s : ℝ≥0) (D : DecZX n m) :
    castDiag hn hm (scaleDiag s D) = scaleDiag s (castDiag hn hm D) := by
  subst hn; subst hm; rfl

theorem gSpider_zero_two_one : gSpider 0 2 1 ≋ cup := by
  have h1 := symm (gSpider_cup_bend 0 1 1)
  have h2 : par wire (gSpider 1 1 1) ≋ idDiag 2 :=
    trans (par_cong (refl wire) v1) par_wire_wire
  have h4 : castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1)) (par cup (idDiag 0)) ≋
      cup := par_empty_right cup
  calc gSpider 0 2 1
      ≋ seq (castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1))
            (par cup (idDiag 0)))
          (castDiag rfl (by omega : 1 + 1 = 1 + 1) (par wire (gSpider 1 1 1))) := h1
    _ ≋ seq cup (idDiag 2) := seq_cong h4 h2
    _ ≋ cup := seq_id_right cup

theorem gSpider_two_zero_one : gSpider 2 0 1 ≋ cap := by
  have h1 := symm (gSpider_cap_bend 1 0 1)
  have h2 : par (gSpider 1 1 1) wire ≋ idDiag 2 :=
    trans (par_cong v1 (refl wire)) par_wire_wire
  have h3 : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap :=
    par_empty_left cap
  calc gSpider 2 0 1
      ≋ seq (castDiag rfl (by omega : (0 + 1) + 1 = 0 + 2) (par (gSpider 1 1 1) wire))
          (castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap)) := h1
    _ ≋ seq (idDiag 2) cap := seq_cong (castDiag_cong _ _ h2) h3
    _ ≋ cap := seq_id_left cap

theorem rSpider_zero_two_zero : rSpider 0 2 Prob.zero ≋ cup := by
  have h1 := symm (rSpider_cup_bend 0 1 Prob.zero)
  have h2 : par wire (rSpider 1 1 Prob.zero) ≋ idDiag 2 :=
    trans (par_cong (refl wire) v2) par_wire_wire
  have h4 : castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1)) (par cup (idDiag 0)) ≋
      cup := par_empty_right cup
  calc rSpider 0 2 Prob.zero
      ≋ seq (castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1))
            (par cup (idDiag 0)))
          (castDiag rfl (by omega : 1 + 1 = 1 + 1) (par wire (rSpider 1 1 Prob.zero))) := h1
    _ ≋ seq cup (idDiag 2) := seq_cong h4 h2
    _ ≋ cup := seq_id_right cup

theorem rSpider_two_zero_zero : rSpider 2 0 Prob.zero ≋ cap := by
  have h1 := symm (rSpider_cap_bend 1 0 Prob.zero)
  have h2 : par (rSpider 1 1 Prob.zero) wire ≋ idDiag 2 :=
    trans (par_cong v2 (refl wire)) par_wire_wire
  have h3 : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap :=
    par_empty_left cap
  calc rSpider 2 0 Prob.zero
      ≋ seq (castDiag rfl (by omega : (0 + 1) + 1 = 0 + 2) (par (rSpider 1 1 Prob.zero) wire))
          (castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap)) := h1
    _ ≋ seq (idDiag 2) cap := seq_cong (castDiag_cong _ _ h2) h3
    _ ≋ cap := seq_id_left cap

/-- Coin rule: `gSpider 0 1 1 ≋ rSpider 0 1 (1/2)` (`main.tex:332`). -/
theorem coin_rule : gSpider 0 1 1 ≋ rSpider 0 1 Prob.half := by
  have hm := rule_m 1
  have hsc : ((1 : ℝ≥0) + 1) / 2 = 1 := by norm_num
  have hfp : Prob.fromParam 1 = Prob.half := by
    apply Prob.ext; simp [Prob.half_val]
  rw [hsc, hfp] at hm
  exact trans hm (scaleDiag_one _)

/-- Reverse form of Rule `M`: any red state with `p ≠ 1` rewrites to a scaled green state. -/
theorem rule_m_rev {p : Prob} (hp : p ≠ Prob.one) :
    rSpider 0 1 p ≋ scaleDiag (2 * p.compl.val) (gSpider 0 1 (p.val / p.compl.val)) := by
  have hne : p.compl.val ≠ 0 := by
    intro h0; apply hp; apply Prob.ext
    have h1 := p.add_compl_val; rw [h0, add_zero] at h1; rw [Prob.one_val]; exact h1
  have hm := rule_m (p.val / p.compl.val)
  rw [Prob.fromParam_toParam hp] at hm
  have hsc : (2 * p.compl.val) * ((1 + p.val / p.compl.val) / 2) = 1 := by
    rw [one_add_div hne, Prob.compl_add_val]; field_simp [hne]
  calc rSpider 0 1 p
      ≋ scaleDiag 1 (rSpider 0 1 p) := symm (scaleDiag_one _)
    _ = scaleDiag ((2 * p.compl.val) * ((1 + p.val / p.compl.val) / 2)) (rSpider 0 1 p) := by
        rw [hsc]
    _ ≋ scaleDiag (2 * p.compl.val)
          (scaleDiag ((1 + p.val / p.compl.val) / 2) (rSpider 0 1 p)) :=
        symm (scaleDiag_mul _ _ _)
    _ ≋ scaleDiag (2 * p.compl.val) (gSpider 0 1 (p.val / p.compl.val)) :=
        scaleDiag_cong _ (symm hm)

/-- Effect form of Rule `M`: `gSpider 1 0 μ ≋ ((1 + μ)/2) · rSpider 1 0 (fromParam μ)`. -/
theorem rule_m_effect (μ : ℝ≥0) :
    gSpider 1 0 μ ≋ scaleDiag ((1 + μ) / 2) (rSpider 1 0 (Prob.fromParam μ)) := by
  have hg := symm (gSpider_cap_bend 0 0 μ)
  have hr := rSpider_cap_bend 0 0 (Prob.fromParam μ)
  have hpar := trans (par_cong (rule_m μ) (refl wire))
    (scaleDiag_par_left ((1 + μ) / 2) (rSpider 0 1 (Prob.fromParam μ)) wire)
  have hseq := seq_cong (castDiag_cong rfl (by omega : (0 + 1) + 1 = 0 + 2) hpar)
    (refl (castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap)))
  rw [scaleDiag_cast] at hseq
  exact trans hg (trans hseq (trans (scaleDiag_seq_left _ _ _) (scaleDiag_cong _ hr)))

theorem gSpider_zero_one_zero :
    gSpider 0 1 0 ≋ scaleDiag (2 : ℝ≥0)⁻¹ (rSpider 0 1 Prob.zero) := by
  have hm := rule_m 0
  have hsc : ((1 : ℝ≥0) + 0) / 2 = (2 : ℝ≥0)⁻¹ := by simp [one_div]
  have hfp : Prob.fromParam 0 = Prob.zero := by apply Prob.ext; simp
  rw [hsc, hfp] at hm; exact hm

theorem gSpider_one_zero_zero :
    gSpider 1 0 0 ≋ scaleDiag (2 : ℝ≥0)⁻¹ (rSpider 1 0 Prob.zero) := by
  have hm := rule_m_effect 0
  have hsc : ((1 : ℝ≥0) + 0) / 2 = (2 : ℝ≥0)⁻¹ := by simp [one_div]
  have hfp : Prob.fromParam 0 = Prob.zero := by apply Prob.ext; simp
  rw [hsc, hfp] at hm; exact hm

/-- `π`-push through a positive green state (`μ ≠ 0`). -/
theorem pi_gSpider_state {μ : ℝ≥0} (hμ : μ ≠ 0) :
    seq (gSpider 0 1 μ) (rSpider 1 1 Prob.one) ≋ scaleDiag μ (gSpider 0 1 μ⁻¹) := by
  have hf2 : seq (rSpider 0 1 (Prob.fromParam μ)) (rSpider 1 1 Prob.one) ≋
      rSpider 0 1 ((Prob.fromParam μ).xor Prob.one) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 1 (Prob.fromParam μ) Prob.one)
  rw [Prob.xor_one, ← Prob.fromParam_inv hμ] at hf2
  have hsc : (1 + μ) / 2 = μ * ((1 + μ⁻¹) / 2) := by field_simp [hμ]; ring
  calc seq (gSpider 0 1 μ) (rSpider 1 1 Prob.one)
      ≋ seq (scaleDiag ((1 + μ) / 2) (rSpider 0 1 (Prob.fromParam μ))) (rSpider 1 1 Prob.one) :=
        seq_cong (rule_m μ) (refl _)
    _ ≋ scaleDiag ((1 + μ) / 2)
          (seq (rSpider 0 1 (Prob.fromParam μ)) (rSpider 1 1 Prob.one)) :=
        scaleDiag_seq_left _ _ _
    _ ≋ scaleDiag ((1 + μ) / 2) (rSpider 0 1 (Prob.fromParam μ⁻¹)) := scaleDiag_cong _ hf2
    _ = scaleDiag (μ * ((1 + μ⁻¹) / 2)) (rSpider 0 1 (Prob.fromParam μ⁻¹)) := by rw [hsc]
    _ ≋ scaleDiag μ (scaleDiag ((1 + μ⁻¹) / 2) (rSpider 0 1 (Prob.fromParam μ⁻¹))) :=
        symm (scaleDiag_mul _ _ _)
    _ ≋ scaleDiag μ (gSpider 0 1 μ⁻¹) := scaleDiag_cong _ (symm (rule_m μ⁻¹))

/-- `π`-push through a positive green effect (`μ ≠ 0`). -/
theorem pi_gSpider_effect {μ : ℝ≥0} (hμ : μ ≠ 0) :
    seq (rSpider 1 1 Prob.one) (gSpider 1 0 μ) ≋ scaleDiag μ (gSpider 1 0 μ⁻¹) := by
  have hf2 : seq (rSpider 1 1 Prob.one) (rSpider 1 0 (Prob.fromParam μ)) ≋
      rSpider 1 0 (Prob.one.xor (Prob.fromParam μ)) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 1 0 0 0 Prob.one (Prob.fromParam μ))
  rw [Prob.xor_comm, Prob.xor_one, ← Prob.fromParam_inv hμ] at hf2
  have hsc : (1 + μ) / 2 = μ * ((1 + μ⁻¹) / 2) := by field_simp [hμ]; ring
  calc seq (rSpider 1 1 Prob.one) (gSpider 1 0 μ)
      ≋ seq (rSpider 1 1 Prob.one)
          (scaleDiag ((1 + μ) / 2) (rSpider 1 0 (Prob.fromParam μ))) :=
        seq_cong (refl _) (rule_m_effect μ)
    _ ≋ scaleDiag ((1 + μ) / 2)
          (seq (rSpider 1 1 Prob.one) (rSpider 1 0 (Prob.fromParam μ))) :=
        scaleDiag_seq_right _ _ _
    _ ≋ scaleDiag ((1 + μ) / 2) (rSpider 1 0 (Prob.fromParam μ⁻¹)) := scaleDiag_cong _ hf2
    _ = scaleDiag (μ * ((1 + μ⁻¹) / 2)) (rSpider 1 0 (Prob.fromParam μ⁻¹)) := by rw [hsc]
    _ ≋ scaleDiag μ (scaleDiag ((1 + μ⁻¹) / 2) (rSpider 1 0 (Prob.fromParam μ⁻¹))) :=
        symm (scaleDiag_mul _ _ _)
    _ ≋ scaleDiag μ (gSpider 1 0 μ⁻¹) := scaleDiag_cong _ (symm (rule_m_effect μ⁻¹))

theorem pi_gSpider_one_zero_one :
    seq (rSpider 1 1 Prob.one) (gSpider 1 0 1) ≋ gSpider 1 0 1 := by
  have h := pi_gSpider_effect (μ := 1) one_ne_zero
  rw [inv_one] at h; exact trans h (scaleDiag_one _)

theorem pi_rSpider_self : seq (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one) ≋ wire := by
  have hf2 : seq (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one) ≋
      rSpider 1 1 (Prob.one.xor Prob.one) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 1 0 0 1 Prob.one Prob.one)
  rw [Prob.xor_one, Prob.compl_one] at hf2
  exact trans hf2 v2

theorem rSpider_zero_one_one_rZeroEffect :
    seq (rSpider 0 1 Prob.one) (rSpider 1 0 Prob.zero) ≋ scalar 0 := by
  have hf2 : seq (rSpider 0 1 Prob.one) (rSpider 1 0 Prob.zero) ≋
      rSpider 0 0 (Prob.one.xor Prob.zero) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 0 Prob.one Prob.zero)
  rw [Prob.xor_zero] at hf2
  have h0 := rSpider_zero_zero Prob.one
  simp only [Prob.compl_one, Prob.zero_val, mul_zero] at h0
  exact trans hf2 h0

theorem rSpider_zero_one_zero_rZeroEffect :
    seq (rSpider 0 1 Prob.zero) (rSpider 1 0 Prob.zero) ≋ scalar 2 := by
  have hf2 : seq (rSpider 0 1 Prob.zero) (rSpider 1 0 Prob.zero) ≋
      rSpider 0 0 (Prob.zero.xor Prob.zero) :=
    trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
      (f2 0 0 0 0 Prob.zero Prob.zero)
  rw [Prob.xor_zero] at hf2
  have h0 := rSpider_zero_zero Prob.zero
  simp only [Prob.compl_zero, Prob.one_val, mul_one] at h0
  exact trans hf2 h0

theorem gSpider_fuse_11 (μ ν : ℝ≥0) :
    seq (gSpider 1 1 μ) (gSpider 1 1 ν) ≋ gSpider 1 1 (μ * ν) :=
  trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) (f1 1 0 0 1 μ ν)

theorem rSpider_fuse_11 (p q : Prob) :
    seq (rSpider 1 1 p) (rSpider 1 1 q) ≋ rSpider 1 1 (p.xor q) :=
  trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) (f2 1 0 0 1 p q)

/-- Extract the parameter `μ` from any green spider `gSpider n m μ` into a detached state
`gSpider 0 1 μ` feeding into a phaseless green spider `gSpider (1 + n) m 1`. -/
theorem gSpider_extract_param (n m : ℕ) (μ : ℝ≥0) :
    gSpider n m μ ≋
      seq (castDiag (Nat.zero_add n) rfl (par (gSpider 0 1 μ) (idDiag n)))
        (gSpider (1 + n) m 1) := by
  have h := f1 0 0 n m μ 1
  rw [mul_one] at h
  have hc := castDiag_cong (Nat.zero_add n) (Nat.zero_add m) h
  rw [castDiag_seq (Nat.zero_add n) (rfl : (0 + 1) + n = 1 + n) (Nat.zero_add m),
    castDiag_comp] at hc
  have hcg : castDiag (Nat.zero_add n) (Nat.zero_add m) (gSpider (0 + n) (0 + m) μ) =
      gSpider n m μ := by
    have hg : ∀ {a b : ℕ} (ha : a = n) (hb : b = m),
        castDiag ha hb (gSpider a b μ) = gSpider n m μ := by
      intro a b ha hb; subst ha; subst hb; rfl
    exact hg _ _
  rw [hcg] at hc
  have hR : castDiag (by omega : 0 + (1 + n) = 1 + n) (Nat.zero_add m)
      (par (idDiag 0) (gSpider (1 + n) m 1)) ≋ gSpider (1 + n) m 1 := par_empty_left _
  exact symm (trans (seq_cong (refl _) (symm hR)) hc)

/-- Extract the parameter `p` from any red spider `rSpider n m p` into a detached state
`rSpider 0 1 p` feeding into a zero-parameter red spider `rSpider (1 + n) m Prob.zero`. -/
theorem rSpider_extract_param (n m : ℕ) (p : Prob) :
    rSpider n m p ≋
      seq (castDiag (Nat.zero_add n) rfl (par (rSpider 0 1 p) (idDiag n)))
        (rSpider (1 + n) m Prob.zero) := by
  have h := f2 0 0 n m p Prob.zero
  rw [Prob.xor_zero] at h
  have hc := castDiag_cong (Nat.zero_add n) (Nat.zero_add m) h
  rw [castDiag_seq (Nat.zero_add n) (rfl : (0 + 1) + n = 1 + n) (Nat.zero_add m),
    castDiag_comp] at hc
  have hcr : castDiag (Nat.zero_add n) (Nat.zero_add m) (rSpider (0 + n) (0 + m) p) =
      rSpider n m p := by
    have hr : ∀ {a b : ℕ} (ha : a = n) (hb : b = m),
        castDiag ha hb (rSpider a b p) = rSpider n m p := by
      intro a b ha hb; subst ha; subst hb; rfl
    exact hr _ _
  rw [hcr] at hc
  have hR : castDiag (by omega : 0 + (1 + n) = 1 + n) (Nat.zero_add m)
      (par (idDiag 0) (rSpider (1 + n) m Prob.zero)) ≋ rSpider (1 + n) m Prob.zero :=
    par_empty_left _
  exact symm (trans (seq_cong (refl _) (symm hR)) hc)

theorem gSpider_copy_erase_right :
    seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1))) ≋
      wire := by
  have h1 := f1 1 1 0 0 1 1
  rw [mul_one] at h1
  have hL : par (gSpider 1 2 1) (idDiag 0) ≋ gSpider 1 2 1 := par_empty_right _
  have hR : par (idDiag 1) (gSpider 1 0 1) ≋ par wire (gSpider 1 0 1) :=
    par_cong idDiag_one (refl _)
  have hstep := trans (seq_cong (symm hL) (castDiag_cong _ _ (symm hR))) h1
  have hc := castDiag_cong (by omega : 1 + 0 = 1) (by omega : 1 + 0 = 1) hstep
  rw [castDiag_seq (by omega : 1 + 0 = 1) (rfl : 2 = 2) (by omega : 1 + 0 = 1)] at hc
  exact trans hc v1

theorem gSpider_copy_erase_left :
    seq (gSpider 1 2 1) (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) ≋
      wire := by
  have hsw : seq (gSpider 1 2 1) swap ≋ gSpider 1 2 1 :=
    trans (seq_cong (refl _) (symm perm_swap)) (gSpider_perm_out 1 _)
  have hnat := perm_nat_par wire (gSpider 1 0 1)
  have hsw_out := swapBlock_zero_right 1
  have hleft : seq swap (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) ≋
      castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1)) := by
    have hA := trans (seq_cong (refl _) (symm hsw_out)) hnat
    have hB := castDiag_cong (rfl : 2 = 2) (Nat.zero_add 1) hA
    have hC : seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1))) (idDiag 1) ≋
        castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1)) := seq_id_right _
    have hsw1 := symm swapBlock_one_one
    have hD : castDiag (rfl : 2 = 2) (Nat.zero_add 1)
        (seq (par wire (gSpider 1 0 1))
          (castDiag (Nat.add_zero 1).symm (Nat.zero_add 1).symm (idDiag 1))) =
        seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1))) (idDiag 1) := rfl
    rw [hD] at hB
    have hE : castDiag (rfl : 2 = 2) (Nat.zero_add 1)
        (seq (swapBlock 1 1) (par (gSpider 1 0 1) wire)) =
        seq (swapBlock 1 1) (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) := rfl
    rw [hE] at hB
    exact trans (seq_cong hsw1 (refl _)) (trans (symm hB) hC)
  calc seq (gSpider 1 2 1) (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire))
      ≋ seq (seq (gSpider 1 2 1) swap)
          (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire)) :=
        seq_cong (symm hsw) (refl _)
    _ ≋ seq (gSpider 1 2 1)
          (seq swap (castDiag rfl (by omega : 0 + 1 = 1) (par (gSpider 1 0 1) wire))) :=
        seq_assoc _ _ _
    _ ≋ seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 1))) :=
        seq_cong (refl _) hleft
    _ ≋ wire := gSpider_copy_erase_right

theorem gSpider_copy_fuse_effects (μ ν : ℝ≥0) :
    seq (gSpider 1 2 1)
      (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 μ) (gSpider 1 0 ν))) ≋
      gSpider 1 0 (μ * ν) := by
  have h1 : seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 ν))) ≋
      gSpider 1 1 ν := by
    have hf := f1 1 1 0 0 1 ν
    rw [one_mul] at hf
    have hL : par (gSpider 1 2 1) (idDiag 0) ≋ gSpider 1 2 1 := par_empty_right _
    have hR : par (idDiag 1) (gSpider 1 0 ν) ≋ par wire (gSpider 1 0 ν) :=
      par_cong idDiag_one (refl _)
    have hstep := trans (seq_cong (symm hL) (castDiag_cong _ _ (symm hR))) hf
    have hc := castDiag_cong (by omega : 1 + 0 = 1) (by omega : 1 + 0 = 1) hstep
    rw [castDiag_seq (by omega : 1 + 0 = 1) (rfl : 2 = 2) (by omega : 1 + 0 = 1)] at hc
    exact hc
  have h2 : seq (gSpider 1 1 ν) (gSpider 1 0 μ) ≋ gSpider 1 0 (μ * ν) := by
    rw [mul_comm μ ν]
    exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) (f1 1 0 0 0 ν μ)
  have hfact : par (gSpider 1 0 μ) (gSpider 1 0 ν) ≋
      seq (par wire (gSpider 1 0 ν)) (par (gSpider 1 0 μ) empty) := by
    calc par (gSpider 1 0 μ) (gSpider 1 0 ν)
        ≋ par (seq wire (gSpider 1 0 μ)) (seq (gSpider 1 0 ν) empty) :=
          par_cong (symm (seq_wire_left _)) (symm (seq_id_right _))
      _ ≋ seq (par wire (gSpider 1 0 ν)) (par (gSpider 1 0 μ) empty) :=
          symm (interchange _ _ _ _)
  have hcast : castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 μ) (gSpider 1 0 ν)) ≋
      seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 ν))) (gSpider 1 0 μ) := by
    have hc := castDiag_cong (rfl : 2 = 2) (by omega : 0 + 0 = 0) hfact
    rw [castDiag_seq (rfl : 2 = 2) (by omega : 1 + 0 = 1) (by omega : 0 + 0 = 0)] at hc
    exact trans hc (seq_cong (refl _) (par_empty_right _))
  calc seq (gSpider 1 2 1)
        (castDiag rfl (by omega : 0 + 0 = 0) (par (gSpider 1 0 μ) (gSpider 1 0 ν)))
      ≋ seq (gSpider 1 2 1)
          (seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 ν))) (gSpider 1 0 μ)) :=
        seq_cong (refl _) hcast
    _ ≋ seq (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (gSpider 1 0 ν))))
          (gSpider 1 0 μ) := symm (seq_assoc _ _ _)
    _ ≋ seq (gSpider 1 1 ν) (gSpider 1 0 μ) := seq_cong h1 (refl _)
    _ ≋ gSpider 1 0 (μ * ν) := h2

theorem rSpider_xor_zero_left :
    seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
      (rSpider 2 1 Prob.zero) ≋ wire := by
  have h := symm (rSpider_extract_param 1 1 Prob.zero)
  have hid : par (rSpider 0 1 Prob.zero) (idDiag 1) ≋ par (rSpider 0 1 Prob.zero) wire :=
    par_cong (refl _) idDiag_one
  exact trans (seq_cong (castDiag_cong _ _ (symm hid)) (refl _)) (trans h v2)

theorem rSpider_xor_zero_right :
    seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
      (rSpider 2 1 Prob.zero) ≋ wire := by
  have hsw : seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
      swap ≋ castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire) := by
    have hnat := perm_nat_par wire (rSpider 0 1 Prob.zero)
    have hsw0 := swapBlock_zero_right 1
    have hA := trans (seq_cong (refl _) (symm swapBlock_one_one)) hnat
    have hB := trans hA (seq_cong hsw0 (refl _))
    have hC := castDiag_cong (by omega : 1 + 0 = 1) (rfl : 1 + 1 = 2) hB
    rw [castDiag_seq (by omega : 1 + 0 = 1) (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2)] at hC
    have hD : castDiag (by omega : 1 + 0 = 1) (rfl : 1 + 1 = 2)
        (seq (castDiag (Nat.add_zero 1).symm (Nat.zero_add 1).symm (idDiag 1))
          (par (rSpider 0 1 Prob.zero) wire)) =
        seq (idDiag 1) (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire)) :=
      rfl
    rw [hD] at hC
    exact trans hC (seq_id_left _)
  have hperm : seq swap (rSpider 2 1 Prob.zero) ≋ rSpider 2 1 Prob.zero :=
    trans (seq_cong (symm perm_swap) (refl _)) (rSpider_perm_in Prob.zero _)
  calc seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
        (rSpider 2 1 Prob.zero)
      ≋ seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero)))
          (seq swap (rSpider 2 1 Prob.zero)) := seq_cong (refl _) (symm hperm)
    _ ≋ seq (seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire (rSpider 0 1 Prob.zero))) swap)
          (rSpider 2 1 Prob.zero) := symm (seq_assoc _ _ _)
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
          (rSpider 2 1 Prob.zero) := seq_cong hsw (refl _)
    _ ≋ wire := rSpider_xor_zero_left

/-- `π`-copy through a green copy spider:
`rSpider 1 1 1 ; gSpider 1 2 1 ≋ gSpider 1 2 1 ; (rSpider 1 1 1 ⊗ rSpider 1 1 1)`. -/
theorem pi_gSpider_copy :
    seq (rSpider 1 1 Prob.one) (gSpider 1 2 1) ≋
      seq (gSpider 1 2 1) (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one)) := by
  have hr11 : rSpider 1 1 Prob.one ≋
      seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
        (rSpider 2 1 Prob.zero) := by
    have h := rSpider_extract_param 1 1 Prob.one
    exact trans h (seq_cong (castDiag_cong _ _ (par_cong (refl _) idDiag_one)) (refl _))
  have hcopy : seq (par (rSpider 0 1 Prob.one) wire) (par (gSpider 1 2 1) (gSpider 1 2 1)) ≋
      par (castDiag (by omega : 0 + 0 = 0) rfl
            (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one))) (gSpider 1 2 1) := by
    have hb := b3_copy 1; rw [Prob.ofBit_one] at hb
    exact trans (interchange _ _ _ _) (par_cong hb (seq_wire_left _))
  -- Swap `rSpider 0 1 1` past `wire`
  have hsw1 : seq (par (rSpider 0 1 Prob.one) wire) swap ≋
      castDiag (by omega : 1 + 0 = 0 + 1) rfl (par wire (rSpider 0 1 Prob.one)) := by
    have hnat := perm_nat_par (rSpider 0 1 Prob.one) wire
    have hsw0 := swapBlock_zero_left 1
    have hP := trans (seq_cong (refl _) (symm swapBlock_one_one)) hnat
    have hQ := trans hP (seq_cong hsw0 (refl _))
    have hR : seq (castDiag (Nat.zero_add 1).symm (Nat.add_zero 1).symm (idDiag 1))
        (par wire (rSpider 0 1 Prob.one)) =
        castDiag (by omega : 1 + 0 = 0 + 1) rfl
          (seq (idDiag (1 + 0)) (par wire (rSpider 0 1 Prob.one))) := rfl
    rw [hR] at hQ
    exact trans hQ (castDiag_cong _ _ (seq_id_left _))
  have hsw_mid :
      seq (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (par wire wire))
        (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
          (par wire (par swap wire))) ≋
      castDiag (by omega : 0 + (0 + (1 + 1)) = (0 + 0) + (1 + 1)) rfl
        (castDiag (by omega : 0 + (1 + (0 + 1)) = 0 + (0 + (1 + 1))) rfl
          (castDiag (by omega : (0 + 1) + (0 + 1) = 0 + (1 + (0 + 1))) rfl
            (par (par (rSpider 0 1 Prob.one) wire) (par (rSpider 0 1 Prob.one) wire)))) := by
    have hA : seq (par (rSpider 0 1 Prob.one) (par wire wire))
        (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 2 + 1 = 1 + 2) (par swap wire)) ≋
        castDiag (by omega : 1 + (0 + 1) = 0 + (1 + 1)) (by omega : 1 + (1 + 1) = 1 + (1 + 1))
          (par wire (par (rSpider 0 1 Prob.one) wire)) := by
      have h1 := symm (par_assoc (rSpider 0 1 Prob.one) wire wire)
      have h2 := trans (interchange (par (rSpider 0 1 Prob.one) wire) wire swap wire)
        (par_cong hsw1 (seq_wire_right wire))
      have h3 := castDiag_cong (Nat.add_assoc 0 1 1) (Nat.add_assoc 1 1 1) h2
      rw [castDiag_seq (Nat.add_assoc 0 1 1) (by omega : 2 + 1 = 1 + 2) (Nat.add_assoc 1 1 1)] at h3
      have h4 : castDiag (Nat.add_assoc 0 1 1) (Nat.add_assoc 1 1 1)
          (par (castDiag (by omega : 1 + 0 = 0 + 1) rfl (par wire (rSpider 0 1 Prob.one))) wire) =
          castDiag (by omega : 1 + (0 + 1) = 0 + (1 + 1)) rfl
            (castDiag (Nat.add_assoc 1 0 1) (Nat.add_assoc 1 1 1)
              (par (par wire (rSpider 0 1 Prob.one)) wire)) := rfl
      rw [h4] at h3
      exact trans (seq_cong h1 (refl _))
        (trans h3 (castDiag_cong _ _ (par_assoc wire (rSpider 0 1 Prob.one) wire)))
    have hB : seq (par (rSpider 0 1 Prob.one) (par (rSpider 0 1 Prob.one) (par wire wire)))
        (par wire (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 2 + 1 = 1 + 2)
          (par swap wire))) ≋
        par (rSpider 0 1 Prob.one)
          (castDiag (by omega : 1 + (0 + 1) = 0 + (1 + 1)) rfl
            (par wire (par (rSpider 0 1 Prob.one) wire))) :=
      trans (interchange _ _ _ _) (par_cong (seq_wire_right _) hA)
    have hC := trans (seq_cong (par_assoc (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)
      (par wire wire)) (refl _)) hB
    have hD : par (rSpider 0 1 Prob.one)
        (castDiag (by omega : 1 + (0 + 1) = 0 + (1 + 1)) rfl
          (par wire (par (rSpider 0 1 Prob.one) wire))) =
        castDiag (by omega : 0 + (1 + (0 + 1)) = 0 + (0 + (1 + 1))) rfl
          (par (rSpider 0 1 Prob.one) (par wire (par (rSpider 0 1 Prob.one) wire))) := rfl
    rw [hD] at hC
    have hE := trans hC (castDiag_cong _ _
      (symm (par_assoc (rSpider 0 1 Prob.one) wire (par (rSpider 0 1 Prob.one) wire))))
    have hF := castDiag_cong (by omega : 0 + (0 + (1 + 1)) = (0 + 0) + (1 + 1)) rfl hE
    have hL_eq : castDiag (by omega : 0 + (0 + (1 + 1)) = (0 + 0) + (1 + 1)) rfl
        (seq (castDiag (Nat.add_assoc 0 0 (1 + 1)) (Nat.add_assoc 1 1 (1 + 1))
              (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (par wire wire)))
          (par wire (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 2 + 1 = 1 + 2)
            (par swap wire)))) =
        seq (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (par wire wire))
          (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
            (par wire (par swap wire))) := rfl
    rw [hL_eq] at hF
    exact hF
  have hmid :
      seq (castDiag (by omega : 0 + 1 = 1) rfl
          (par (castDiag (by omega : 0 + 0 = 0) rfl
              (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one))) (gSpider 1 2 1)))
        (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
          (par wire (par swap wire))) ≋
      seq (gSpider 1 2 1)
        (par (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
          (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))) := by
    have hfact : par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (gSpider 1 2 1) ≋
        seq (par empty (gSpider 1 2 1))
          (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (par wire wire)) := by
      calc par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (gSpider 1 2 1)
          ≋ par (seq empty (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)))
              (seq (gSpider 1 2 1) (par wire wire)) :=
            par_cong (symm (seq_id_left _))
              (symm (trans (seq_cong (refl _) par_wire_wire) (seq_id_right _)))
        _ ≋ seq (par empty (gSpider 1 2 1))
              (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (par wire wire)) :=
            symm (interchange _ _ _ _)
    have h1 : castDiag (by omega : 0 + 1 = 1) rfl
        (par (castDiag (by omega : 0 + 0 = 0) rfl
            (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one))) (gSpider 1 2 1)) =
        castDiag (by omega : (0 + 0) + 1 = 1) rfl
          (par (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one)) (gSpider 1 2 1)) := rfl
    rw [h1]
    have h2 := castDiag_cong (by omega : (0 + 0) + 1 = 1) (rfl : 2 + 2 = 2 + 2) hfact
    rw [castDiag_seq (by omega : (0 + 0) + 1 = 1) (by omega : (0 + 0) + 2 = 2) rfl] at h2
    have hstep := trans
      (seq_cong h2 (refl (castDiag (by omega : 1 + (2 + 1) = 2 + 2)
        (by omega : 1 + (2 + 1) = 2 + 2) (par wire (par swap wire)))))
      (seq_assoc _ _ _)
    have hmid_r := castDiag_cong (by omega : (0 + 0) + 2 = 2) (rfl : 2 + 2 = 2 + 2) hsw_mid
    rw [castDiag_seq (by omega : (0 + 0) + 2 = 2) (rfl : 2 + 2 = 2 + 2) rfl] at hmid_r
    have hres_eq : castDiag (by omega : (0 + 0) + 2 = 2) (rfl : 2 + 2 = 2 + 2)
        (castDiag (by omega : 0 + (0 + (1 + 1)) = (0 + 0) + (1 + 1)) rfl
          (castDiag (by omega : 0 + (1 + (0 + 1)) = 0 + (0 + (1 + 1))) rfl
            (castDiag (by omega : (0 + 1) + (0 + 1) = 0 + (1 + (0 + 1))) rfl
              (par (par (rSpider 0 1 Prob.one) wire) (par (rSpider 0 1 Prob.one) wire))))) =
        par (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
          (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire)) := rfl
    rw [hres_eq] at hmid_r
    have hL_emp : castDiag (by omega : (0 + 0) + 1 = 1) (by omega : (0 + 0) + 2 = 2)
        (par empty (gSpider 1 2 1)) ≋ gSpider 1 2 1 := par_empty_left (gSpider 1 2 1)
    exact trans hstep (seq_cong hL_emp hmid_r)
  have hpar_r : seq
      (par (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
        (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire)))
      (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) ≋
      par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one) :=
    trans (interchange _ _ _ _) (par_cong (symm hr11) (symm hr11))
  calc seq (rSpider 1 1 Prob.one) (gSpider 1 2 1)
      ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
            (rSpider 2 1 Prob.zero)) (gSpider 1 2 1) := seq_cong hr11 (refl _)
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
          (seq (rSpider 2 1 Prob.zero) (gSpider 1 2 1)) := seq_assoc _ _ _
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
          (seq (par (gSpider 1 2 1) (gSpider 1 2 1))
            (seq (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
                  (par wire (par swap wire)))
              (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)))) := seq_cong (refl _) b1
    _ ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
            (par (gSpider 1 2 1) (gSpider 1 2 1)))
          (seq (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
                (par wire (par swap wire)))
            (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) := symm (seq_assoc _ _ _)
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl
            (par (castDiag (by omega : 0 + 0 = 0) rfl
                (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one))) (gSpider 1 2 1)))
          (seq (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
                (par wire (par swap wire)))
            (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) :=
        seq_cong (by
          have hc := castDiag_cong (by omega : 0 + 1 = 1) rfl hcopy
          rw [castDiag_seq (by omega : 0 + 1 = 1) rfl rfl] at hc; exact hc) (refl _)
    _ ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) rfl
              (par (castDiag (by omega : 0 + 0 = 0) rfl
                  (par (rSpider 0 1 Prob.one) (rSpider 0 1 Prob.one))) (gSpider 1 2 1)))
            (castDiag (by omega : 1 + (2 + 1) = 2 + 2) (by omega : 1 + (2 + 1) = 2 + 2)
              (par wire (par swap wire))))
          (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) := symm (seq_assoc _ _ _)
    _ ≋ seq (seq (gSpider 1 2 1)
            (par (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
              (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))))
          (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero)) := seq_cong hmid (refl _)
    _ ≋ seq (gSpider 1 2 1)
          (seq (par (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire))
              (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.one) wire)))
            (par (rSpider 2 1 Prob.zero) (rSpider 2 1 Prob.zero))) := seq_assoc _ _ _
    _ ≋ seq (gSpider 1 2 1) (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one)) :=
        seq_cong (refl _) hpar_r

/-- Parallel composition of a state `s : 0 → m` and an effect `e : n → 0` equals `seq e s`. -/
theorem par_state_effect_eq_seq {n m : ℕ} (s : DecZX 0 m) (e : DecZX n 0) :
    castDiag (Nat.zero_add n) (Nat.add_zero m) (par s e) ≋ seq e s := by
  have h1 : par s e ≋ seq (par empty e) (par s empty) :=
    trans (par_cong (symm (seq_id_left s)) (symm (seq_id_right e))) (symm (interchange _ _ _ _))
  have hc := castDiag_cong (Nat.zero_add n) (Nat.add_zero m) h1
  rw [castDiag_seq (Nat.zero_add n) (by omega : 0 + 0 = 0) (Nat.add_zero m)] at hc
  exact trans hc (seq_cong (par_empty_left e) (par_empty_right s))

/-- Parallel composition of an effect `e : n → 0` and a state `s : 0 → m` equals `seq e s`. -/
theorem par_effect_state_eq_seq {n m : ℕ} (e : DecZX n 0) (s : DecZX 0 m) :
    castDiag (Nat.add_zero n) (Nat.zero_add m) (par e s) ≋ seq e s := by
  have h1 : par e s ≋ seq (par e empty) (par empty s) :=
    trans (par_cong (symm (seq_id_right e)) (symm (seq_id_left s))) (symm (interchange _ _ _ _))
  have hc := castDiag_cong (Nat.add_zero n) (Nat.zero_add m) h1
  rw [castDiag_seq (Nat.add_zero n) (by omega : 0 + 0 = 0) (Nat.zero_add m)] at hc
  exact trans hc (seq_cong (par_empty_right e) (par_empty_left s))

/-- Maximally mixed red spider disconnects: `rSpider 1 1 (1/2) ≋ gSpider 1 0 1 ; gSpider 0 1 1`. -/
theorem rSpider_half_explode :
    rSpider 1 1 Prob.half ≋ seq (gSpider 1 0 1) (gSpider 0 1 1) := by
  have h02 : rSpider 0 2 Prob.half ≋
      castDiag (by omega : 0 + 0 = 0) rfl (par (gSpider 0 1 1) (gSpider 0 1 1)) := by
    have he := rSpider_extract_param 0 2 Prob.half
    have hL : castDiag (Nat.zero_add 0) (rfl : 1 + 0 = 1)
        (par (rSpider 0 1 Prob.half) (idDiag 0)) ≋ gSpider 0 1 1 :=
      trans (par_empty_right (rSpider 0 1 Prob.half)) (symm coin_rule)
    exact trans he (trans (seq_cong hL (refl _)) b4_copy)
  have hL_bend : rSpider 1 1 Prob.half ≋
      seq (castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2) (par (rSpider 0 2 Prob.half) wire))
        (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) :=
    symm (rSpider_cap_bend 0 1 Prob.half)
  have hR_step :
      seq (castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2)
            (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gSpider 0 1 1) (gSpider 0 1 1))) wire))
        (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) ≋
      seq (gSpider 1 0 1) (gSpider 0 1 1) := by
    have hpa : castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2)
          (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gSpider 0 1 1) (gSpider 0 1 1))) wire) ≋
        castDiag (by omega : 0 + (0 + 1) = 1) rfl
          (par (gSpider 0 1 1) (par (gSpider 0 1 1) wire)) := by
      have h1 : castDiag rfl (by omega : (1 + 1) + 1 = 1 + 2)
            (par (castDiag (by omega : 0 + 0 = 0) rfl (par (gSpider 0 1 1) (gSpider 0 1 1))) wire) =
          castDiag (by omega : (0 + 0) + 1 = 1) (by omega : (1 + 1) + 1 = 1 + (1 + 1))
            (par (par (gSpider 0 1 1) (gSpider 0 1 1)) wire) := rfl
      rw [h1]
      have h2 := castDiag_cong (by omega : 0 + (0 + 1) = 1) (rfl : 1 + (1 + 1) = 1 + 2)
        (par_assoc (gSpider 0 1 1) (gSpider 0 1 1) wire)
      rw [castDiag_comp] at h2; exact h2
    have hcap : castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap) ≋
        castDiag rfl (by omega : 1 + 0 = 1) (par wire cap) :=
      castDiag_cong rfl _ (par_cong idDiag_one (refl cap))
    have hinter : seq (par (gSpider 0 1 1) (par (gSpider 0 1 1) wire)) (par wire cap) ≋
        par (gSpider 0 1 1) (gSpider 1 0 1) := by
      have hgb : seq (par (gSpider 0 1 1) wire) cap ≋ gSpider 1 0 1 := by
        have h := gSpider_cap_bend 0 0 1
        have hc : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap :=
          par_empty_left cap
        exact trans (seq_cong (refl _) (symm hc)) h
      exact trans (interchange _ _ _ _) (par_cong (seq_wire_right _) hgb)
    have hc := castDiag_cong (by omega : 0 + (0 + 1) = 1) (by omega : 1 + 0 = 1) hinter
    rw [castDiag_seq (by omega : 0 + (0 + 1) = 1) (rfl : 1 + 2 = 1 + 2) (by omega : 1 + 0 = 1)]
      at hc
    exact trans (seq_cong hpa hcap) (trans hc (par_state_effect_eq_seq _ _))
  exact trans hL_bend
    (trans (seq_cong (castDiag_cong rfl _ (par_cong h02 (refl wire))) (refl _)) hR_step)

/-- Post-selecting one branch of a green copy with `⟨0|` yields `⟨0| ; |0⟩`. -/
theorem gSpider_copy_rZeroEffect_left :
    seq (gSpider 1 2 1) (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) ≋
      seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := by
  have hA : seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
      (gSpider 2 1 1) ≋ seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := by
    have hb0 := b3_copy 0; rw [Prob.ofBit_zero] at hb0
    have hL : seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
          (gSpider 2 1 1) ≋
        seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
              (par (seq (rSpider 0 1 Prob.zero) (gSpider 1 2 1)) wire))
          (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) := by
      have h1 : seq (par (rSpider 0 1 Prob.zero) wire) (par (gSpider 1 2 1) wire) ≋
          par (seq (rSpider 0 1 Prob.zero) (gSpider 1 2 1)) wire :=
        trans (interchange _ _ _ _) (par_cong (refl _) (seq_wire_left wire))
      have hc := castDiag_cong (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) h1
      rw [castDiag_seq (by omega : 0 + 1 = 1) (rfl : 1 + 1 = 1 + 1) (by omega : 2 + 1 = 1 + 2)]
        at hc
      calc seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
              (gSpider 2 1 1)
          ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
              (seq (castDiag rfl (by omega : 2 + 1 = 1 + 2) (par (gSpider 1 2 1) wire))
                (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap))) :=
            seq_cong (refl _) (symm (gSpider_cap_bend 1 1 1))
        _ ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
                (castDiag rfl (by omega : 2 + 1 = 1 + 2) (par (gSpider 1 2 1) wire)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) :=
            symm (seq_assoc _ _ _)
        _ ≋ seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
                (par (seq (rSpider 0 1 Prob.zero) (gSpider 1 2 1)) wire))
              (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) :=
            seq_cong hc (refl _)
    have hR : seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
              (par (castDiag (by omega : 0 + 0 = 0) rfl
                (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) wire))
          (castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap)) ≋
        seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := by
      have hpa : castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
            (par (castDiag (by omega : 0 + 0 = 0) rfl
              (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) wire) ≋
          castDiag (by omega : 0 + (0 + 1) = 1) rfl
            (par (rSpider 0 1 Prob.zero) (par (rSpider 0 1 Prob.zero) wire)) := by
        have h1 : castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
              (par (castDiag (by omega : 0 + 0 = 0) rfl
                (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero))) wire) =
            castDiag (by omega : (0 + 0) + 1 = 1) (by omega : (1 + 1) + 1 = 1 + (1 + 1))
              (par (par (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero)) wire) := rfl
        rw [h1]
        have h2 := castDiag_cong (by omega : 0 + (0 + 1) = 1) (rfl : 1 + (1 + 1) = 1 + 2)
          (par_assoc (rSpider 0 1 Prob.zero) (rSpider 0 1 Prob.zero) wire)
        rw [castDiag_comp] at h2; exact h2
      have hcap : castDiag rfl (by omega : 1 + 0 = 1) (par (idDiag 1) cap) ≋
          castDiag rfl (by omega : 1 + 0 = 1) (par wire cap) :=
        castDiag_cong rfl _ (par_cong idDiag_one (refl cap))
      have hrb : seq (par (rSpider 0 1 Prob.zero) wire) cap ≋ rSpider 1 0 Prob.zero := by
        have h := rSpider_cap_bend 0 0 Prob.zero
        have hc : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap :=
          par_empty_left cap
        exact trans (seq_cong (refl _) (symm hc)) h
      have hinter : seq (par (rSpider 0 1 Prob.zero) (par (rSpider 0 1 Prob.zero) wire))
            (par wire cap) ≋ par (rSpider 0 1 Prob.zero) (rSpider 1 0 Prob.zero) :=
        trans (interchange _ _ _ _) (par_cong (seq_wire_right _) hrb)
      have hc := castDiag_cong (by omega : 0 + (0 + 1) = 1) (by omega : 1 + 0 = 1) hinter
      rw [castDiag_seq (by omega : 0 + (0 + 1) = 1) (rfl : 1 + 2 = 1 + 2) (by omega : 1 + 0 = 1)]
        at hc
      exact trans (seq_cong hpa hcap) (trans hc (par_state_effect_eq_seq _ _))
    exact trans hL
      (trans (seq_cong (castDiag_cong _ _ (par_cong hb0 (refl wire))) (refl _)) hR)
  have hcup_r : seq cup (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) ≋
      rSpider 0 1 Prob.zero := by
    have hnat := perm_nat_par (rSpider 1 0 Prob.zero) wire
    have hsw0 := swapBlock_zero_left 1
    have hsw1 : seq swap (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) ≋
        castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)) := by
      have h1 : seq (par (rSpider 1 0 Prob.zero) wire) (swapBlock 0 1) ≋
          castDiag rfl (by omega : 0 + 1 = 1 + 0) (par (rSpider 1 0 Prob.zero) wire) := by
        have h := seq_cong (refl (par (rSpider 1 0 Prob.zero) wire)) hsw0
        rw [seq_castDiag_id_right] at h
        exact trans h (castDiag_cong rfl _ (seq_id_right _))
      have h2 : seq (swapBlock 1 1) (par wire (rSpider 1 0 Prob.zero)) ≋
          seq swap (par wire (rSpider 1 0 Prob.zero)) := seq_cong swapBlock_one_one (refl _)
      have h3 := trans (symm h1) (trans hnat h2)
      have h4 := seq_cong (refl swap) (castDiag_cong rfl (by omega : 1 + 0 = 1) h3)
      rw [castDiag_comp, castDiag_seq rfl rfl (by omega : 1 + 0 = 1)] at h4
      have h5 : seq swap (seq swap (castDiag rfl (by omega : 1 + 0 = 1)
            (par wire (rSpider 1 0 Prob.zero)))) ≋
          castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)) := by
        have hss : seq swap swap ≋ idDiag 2 :=
          trans (seq_cong (symm swapBlock_one_one) (symm swapBlock_one_one)) (swapBlock_self 1 1)
        exact trans (symm (seq_assoc _ _ _)) (trans (seq_cong hss (refl _)) (seq_id_left _))
      exact trans h4 h5
    have hbend := rSpider_cup_bend 0 0 Prob.zero
    have hcup0 : castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + 1)
        (par cup (idDiag 0)) ≋ cup := par_empty_right cup
    calc seq cup (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire))
        ≋ seq (seq cup swap)
            (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) :=
          seq_cong (symm cup_symm) (refl _)
      _ ≋ seq cup (seq swap
            (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire))) :=
          seq_assoc _ _ _
      _ ≋ seq cup (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))) :=
          seq_cong (refl cup) hsw1
      _ ≋ seq (castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + 1) (par cup (idDiag 0)))
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))) :=
          seq_cong (symm hcup0) (refl _)
      _ ≋ rSpider 0 1 Prob.zero := hbend
  -- Now substitute `gSpider_cup_bend 1 1 1` and slide `rSpider 1 0 0` across `gSpider 2 1 1`
  have hslide :
      seq (par wire (gSpider 2 1 1))
        (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) ≋
      seq (castDiag rfl (by omega : 0 + 2 = 2) (par (rSpider 1 0 Prob.zero) (idDiag 2)))
        (gSpider 2 1 1) := by
    have h1 : seq (par wire (gSpider 2 1 1)) (par (rSpider 1 0 Prob.zero) wire) ≋
        par (rSpider 1 0 Prob.zero) (gSpider 2 1 1) :=
      trans (interchange _ _ _ _) (par_cong (seq_wire_left _) (seq_wire_right _))
    have h2 : par (rSpider 1 0 Prob.zero) (gSpider 2 1 1) ≋
        seq (par (rSpider 1 0 Prob.zero) (idDiag 2)) (par empty (gSpider 2 1 1)) :=
      trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _))) (symm (interchange _ _ _ _))
    have hc := castDiag_cong (rfl : 1 + 2 = 1 + 2) (by omega : 0 + 1 = 1) (trans h1 h2)
    rw [castDiag_seq rfl rfl (by omega : 0 + 1 = 1),
      castDiag_seq rfl (by omega : 0 + 2 = 2) (by omega : 0 + 1 = 1)] at hc
    exact trans hc (seq_cong (refl _) (par_empty_left _))
  have hfront :
      seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)))
        (castDiag rfl (by omega : 0 + 2 = 2) (par (rSpider 1 0 Prob.zero) (idDiag 2))) ≋
      castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire) := by
    have hid2 : par (rSpider 1 0 Prob.zero) (idDiag 2) ≋
        castDiag (by omega : (1 + 1) + 1 = 1 + 2) (by omega : (0 + 1) + 1 = 0 + 2)
          (par (par (rSpider 1 0 Prob.zero) wire) wire) := by
      have h1 : par (rSpider 1 0 Prob.zero) (idDiag 2) ≋
          par (rSpider 1 0 Prob.zero) (par wire wire) := par_cong (refl _) (symm par_wire_wire)
      exact trans h1 (symm (par_assoc _ _ _))
    have h2 : seq (par cup wire)
          (par (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) wire) ≋
        par (rSpider 0 1 Prob.zero) wire :=
      trans (interchange _ _ _ _) (par_cong hcup_r (seq_wire_left wire))
    have hcupw : castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)) ≋
        castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire) :=
      castDiag_cong _ _ (par_cong (refl cup) idDiag_one)
    have hmid_eq : castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 2 = 2)
          (castDiag (by omega : (1 + 1) + 1 = 1 + 2) (by omega : (0 + 1) + 1 = 0 + 2)
            (par (par (rSpider 1 0 Prob.zero) wire) wire)) =
        par (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) wire := by
      rw [castDiag_comp]; rfl
    have hc := castDiag_cong (by omega : 0 + 1 = 1) (rfl : 1 + 1 = 2) h2
    rw [castDiag_seq (by omega : 0 + 1 = 1) (rfl : 2 + 1 = 2 + 1) rfl] at hc
    have hcast_mid : seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire))
          (castDiag rfl (by omega : 0 + 2 = 2) (par (rSpider 1 0 Prob.zero) (idDiag 2))) ≋
        seq (castDiag (by omega : 0 + 1 = 1) rfl (par cup wire))
          (par (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) wire) := by
      have hs := seq_cong (refl (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2)
          (par cup wire))) (castDiag_cong rfl (by omega : 0 + 2 = 2) hid2)
      have heq : seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire))
            (castDiag rfl (by omega : 0 + 2 = 2)
              (castDiag (by omega : (1 + 1) + 1 = 1 + 2) (by omega : (0 + 1) + 1 = 0 + 2)
                (par (par (rSpider 1 0 Prob.zero) wire) wire))) =
          seq (castDiag (by omega : 0 + 1 = 1) rfl (par cup wire))
            (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 2 = 2)
              (castDiag (by omega : (1 + 1) + 1 = 1 + 2) (by omega : (0 + 1) + 1 = 0 + 2)
                (par (par (rSpider 1 0 Prob.zero) wire) wire))) := by
        rw [← castDiag_seq (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 2 = 2),
          castDiag_seq (by omega : 0 + 1 = 1) rfl (by omega : 0 + 2 = 2)]
      rw [heq, hmid_eq] at hs; exact hs
    exact trans (seq_cong hcupw (refl _)) (trans hcast_mid hc)
  calc seq (gSpider 1 2 1)
          (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire))
      ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)))
              (par wire (gSpider 2 1 1)))
          (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) :=
        seq_cong (symm (gSpider_cup_bend 1 1 1)) (refl _)
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)))
          (seq (par wire (gSpider 2 1 1))
            (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire))) :=
        seq_assoc _ _ _
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)))
          (seq (castDiag rfl (by omega : 0 + 2 = 2) (par (rSpider 1 0 Prob.zero) (idDiag 2)))
            (gSpider 2 1 1)) := seq_cong (refl _) hslide
    _ ≋ seq (seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup (idDiag 1)))
              (castDiag rfl (by omega : 0 + 2 = 2) (par (rSpider 1 0 Prob.zero) (idDiag 2))))
          (gSpider 2 1 1) := symm (seq_assoc _ _ _)
    _ ≋ seq (castDiag (by omega : 0 + 1 = 1) rfl (par (rSpider 0 1 Prob.zero) wire))
          (gSpider 2 1 1) := seq_cong hfront (refl _)
    _ ≋ seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := hA

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
