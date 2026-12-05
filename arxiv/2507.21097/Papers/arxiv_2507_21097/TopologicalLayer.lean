module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Itzhak Weinberg, "Singularity
   Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein Bottle
   Illusions", arXiv:2507.21097, https://arxiv.org/abs/2507.21097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Ring

/-!
# Topological Cipher Layer (Klein Bottle Simulation)

This module formalizes Layer 1 of the Singularity Cipher from Abraham Itzhak Weinberg,
*Singularity Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein
Bottle Illusions* (`arXiv:2507.21097`, Section 1.1 `main.tex:80–85`, Section 4.2
`main.tex:207–215` Eq. (1), and Section 5 `main.tex:233–294`).

## Main definitions

- `symbolEncrypt`, `symbolDecrypt`, `symbolCipherEquiv`: symbol-level two-twist cipher
  $E(c) = T_2(T_1(c))$ and $D(c) = T_1^{-1}(T_2^{-1}(c))$ on an alphabet $\mathcal{A}$.
- `wordEncrypt`, `wordDecrypt`: pointwise lifting of symbol twists to plaintext strings
  $m \in \mathcal{A}^*$.
- `messageEncrypt`, `messageDecrypt`: general message-level two-twist cipher on $\mathcal{A}^*$.
- `kleinGlide`, `kleinShift`, `kleinTwist`: finite Klein-bottle group action on
  $\mathbb{Z}/2m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ satisfying the Klein bottle relation
  $a b a^{-1} b = 1$.
- `posShiftTwist`: concrete position-dependent modular-shift and reversal twist on
  $\mathrm{List}\ (\mathbb{Z}/n\mathbb{Z})$.

## Main results

- `symbolDecrypt_symbolEncrypt`, `symbolEncrypt_symbolDecrypt`: exact symbol-level inversion.
- `wordDecrypt_wordEncrypt`, `messageDecrypt_messageEncrypt`: word- and message-level inversion.
- `klein_group_relation`, `klein_nonabelian`: Klein-bottle relation and non-commutativity for
  $n \ge 3$.
- `posShiftTwist_not_symbolwise`: position-dependent twists cannot be represented as any
  monoalphabetic map when $s \ne 0$.
-/

public section

namespace Papers.arxiv_2507_21097

section SymbolLayer

variable {α : Type*}

/-- Symbol-level topological cipher encryption $E(c) = T_2(T_1(c))$ (`main.tex:83, 212`). -/
def symbolEncrypt (T₁ T₂ : Equiv.Perm α) (c : α) : α :=
  T₂ (T₁ c)

/-- Symbol-level topological cipher decryption $D(c) = T_1^{-1}(T_2^{-1}(c))$
(`main.tex:83, 212`). -/
def symbolDecrypt (T₁ T₂ : Equiv.Perm α) (c : α) : α :=
  T₁.symm (T₂.symm c)

/-- Bundled symbol-level encryption equivalence $T_2 \circ T_1 \in \mathrm{Perm}(\mathcal{A})$. -/
def symbolCipherEquiv (T₁ T₂ : Equiv.Perm α) : Equiv.Perm α :=
  T₁.trans T₂

/-- Evaluating `symbolCipherEquiv` agrees with `symbolEncrypt`. -/
theorem symbolCipherEquiv_apply (T₁ T₂ : Equiv.Perm α) (c : α) :
    symbolCipherEquiv T₁ T₂ c = symbolEncrypt T₁ T₂ c := by
  rfl

/-- Evaluating the inverse of `symbolCipherEquiv` agrees with `symbolDecrypt`. -/
theorem symbolCipherEquiv_symm_apply (T₁ T₂ : Equiv.Perm α) (c : α) :
    (symbolCipherEquiv T₁ T₂).symm c = symbolDecrypt T₁ T₂ c := by
  rfl

/-- In `Equiv.Perm`, `symbolCipherEquiv T₁ T₂` equals the group product `T₂ * T₁`. -/
theorem symbolCipherEquiv_eq_mul (T₁ T₂ : Equiv.Perm α) :
    symbolCipherEquiv T₁ T₂ = T₂ * T₁ := by
  rfl

/-- Symbol-level encryption acts as the group product `T₂ * T₁`. -/
theorem symbolEncrypt_eq_mul_apply (T₁ T₂ : Equiv.Perm α) (c : α) :
    symbolEncrypt T₁ T₂ c = (T₂ * T₁) c := by
  rfl

/-- Symbol-level decryption acts as the inverse group product `(T₂ * T₁)⁻¹`. -/
theorem symbolDecrypt_eq_inv_mul_apply (T₁ T₂ : Equiv.Perm α) (c : α) :
    symbolDecrypt T₁ T₂ c = (T₂ * T₁)⁻¹ c := by
  rfl

/-- Applying `symbolDecrypt` after `symbolEncrypt` recovers the original symbol
(`main.tex:83, 212`). -/
@[simp]
theorem symbolDecrypt_symbolEncrypt (T₁ T₂ : Equiv.Perm α) (c : α) :
    symbolDecrypt T₁ T₂ (symbolEncrypt T₁ T₂ c) = c := by
  change T₁.symm (T₂.symm (T₂ (T₁ c))) = c
  simp

/-- Applying `symbolEncrypt` after `symbolDecrypt` recovers the ciphertext symbol. -/
@[simp]
theorem symbolEncrypt_symbolDecrypt (T₁ T₂ : Equiv.Perm α) (c : α) :
    symbolEncrypt T₁ T₂ (symbolDecrypt T₁ T₂ c) = c := by
  change T₂ (T₁ (T₁.symm (T₂.symm c))) = c
  simp

/-- Symbol-level encryption is bijective on $\mathcal{A}$. -/
theorem symbolEncrypt_bijective (T₁ T₂ : Equiv.Perm α) :
    Function.Bijective (symbolEncrypt T₁ T₂) :=
  (symbolCipherEquiv T₁ T₂).bijective

/-- Symbol-level encryption is injective on $\mathcal{A}$. -/
theorem symbolEncrypt_injective (T₁ T₂ : Equiv.Perm α) :
    Function.Injective (symbolEncrypt T₁ T₂) :=
  (symbolCipherEquiv T₁ T₂).injective

/-- Pointwise lifting of the symbol-level topological cipher to strings $m \in \mathcal{A}^*$. -/
def wordEncrypt (T₁ T₂ : Equiv.Perm α) (m : List α) : List α :=
  m.map (symbolEncrypt T₁ T₂)

/-- Pointwise lifting of symbol-level decryption to ciphertext strings $c \in \mathcal{A}^*$. -/
def wordDecrypt (T₁ T₂ : Equiv.Perm α) (c : List α) : List α :=
  c.map (symbolDecrypt T₁ T₂)

/-- `wordEncrypt` preserves the empty message. -/
@[simp]
theorem wordEncrypt_nil (T₁ T₂ : Equiv.Perm α) :
    wordEncrypt T₁ T₂ [] = [] := by
  rfl

/-- `wordEncrypt` acts symbol-by-symbol on cons lists. -/
@[simp]
theorem wordEncrypt_cons (T₁ T₂ : Equiv.Perm α) (c : α) (m : List α) :
    wordEncrypt T₁ T₂ (c :: m) = symbolEncrypt T₁ T₂ c :: wordEncrypt T₁ T₂ m := by
  rfl

/-- `wordDecrypt` preserves the empty message. -/
@[simp]
theorem wordDecrypt_nil (T₁ T₂ : Equiv.Perm α) :
    wordDecrypt T₁ T₂ [] = [] := by
  rfl

/-- `wordDecrypt` acts symbol-by-symbol on cons lists. -/
@[simp]
theorem wordDecrypt_cons (T₁ T₂ : Equiv.Perm α) (c : α) (m : List α) :
    wordDecrypt T₁ T₂ (c :: m) = symbolDecrypt T₁ T₂ c :: wordDecrypt T₁ T₂ m := by
  rfl

/-- `wordEncrypt` preserves message length. -/
@[simp]
theorem wordEncrypt_length (T₁ T₂ : Equiv.Perm α) (m : List α) :
    (wordEncrypt T₁ T₂ m).length = m.length :=
  List.length_map _

/-- `wordDecrypt` preserves message length. -/
@[simp]
theorem wordDecrypt_length (T₁ T₂ : Equiv.Perm α) (c : List α) :
    (wordDecrypt T₁ T₂ c).length = c.length :=
  List.length_map _

/-- `wordEncrypt` equals mapping by the single composite permutation `T₂ * T₁`. -/
theorem wordEncrypt_eq_map_mul (T₁ T₂ : Equiv.Perm α) (m : List α) :
    wordEncrypt T₁ T₂ m = m.map (fun c ↦ (T₂ * T₁) c) := by
  rfl

/-- `wordDecrypt` equals mapping by the inverse composite permutation `(T₂ * T₁)⁻¹`. -/
theorem wordDecrypt_eq_map_inv_mul (T₁ T₂ : Equiv.Perm α) (c : List α) :
    wordDecrypt T₁ T₂ c = c.map (fun x ↦ (T₂ * T₁)⁻¹ x) := by
  rfl

/-- Symbol-wise `wordDecrypt` inverts `wordEncrypt` on every message $m \in \mathcal{A}^*$. -/
@[simp]
theorem wordDecrypt_wordEncrypt (T₁ T₂ : Equiv.Perm α) (m : List α) :
    wordDecrypt T₁ T₂ (wordEncrypt T₁ T₂ m) = m := by
  induction m with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Symbol-wise `wordEncrypt` inverts `wordDecrypt` on every ciphertext $c \in \mathcal{A}^*$. -/
@[simp]
theorem wordEncrypt_wordDecrypt (T₁ T₂ : Equiv.Perm α) (c : List α) :
    wordEncrypt T₁ T₂ (wordDecrypt T₁ T₂ c) = c := by
  induction c with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Symbol-wise `wordEncrypt` is injective on $\mathcal{A}^*$. -/
theorem wordEncrypt_injective (T₁ T₂ : Equiv.Perm α) :
    Function.Injective (wordEncrypt T₁ T₂) := by
  intro m₁ m₂ h
  have hdec := congrArg (wordDecrypt T₁ T₂) h
  simpa using hdec

/-- Symbol-wise `wordEncrypt` is bijective on $\mathcal{A}^*$. -/
theorem wordEncrypt_bijective (T₁ T₂ : Equiv.Perm α) :
    Function.Bijective (wordEncrypt T₁ T₂) := by
  refine ⟨wordEncrypt_injective T₁ T₂, fun c ↦ ⟨wordDecrypt T₁ T₂ c, ?_⟩⟩
  exact wordEncrypt_wordDecrypt T₁ T₂ c

/-- Indexing into `wordEncrypt T₁ T₂ m` applies `symbolEncrypt T₁ T₂` to `m[i]`. -/
theorem wordEncrypt_getElem (T₁ T₂ : Equiv.Perm α) (m : List α) (i : ℕ)
    (hi : i < m.length) :
    (wordEncrypt T₁ T₂ m)[i]'(by simpa using hi) = symbolEncrypt T₁ T₂ m[i] := by
  simp [wordEncrypt]

end SymbolLayer

section MessageLayer

variable {α : Type*}

/-- Message-level topological encryption $c_2 = T_2(T_1(m))$ for general invertible message
twists $T_1, T_2 \in \mathrm{Perm}(\mathcal{A}^*)$ (`main.tex:215, 249–250`). -/
def messageEncrypt (T₁ T₂ : Equiv.Perm (List α)) (m : List α) : List α :=
  T₂ (T₁ m)

/-- Message-level topological decryption $m = T_1^{-1}(T_2^{-1}(c_2))$ (`main.tex:285–286`). -/
def messageDecrypt (T₁ T₂ : Equiv.Perm (List α)) (c : List α) : List α :=
  T₁.symm (T₂.symm c)

/-- Message-level `messageDecrypt` inverts `messageEncrypt`. -/
@[simp]
theorem messageDecrypt_messageEncrypt (T₁ T₂ : Equiv.Perm (List α)) (m : List α) :
    messageDecrypt T₁ T₂ (messageEncrypt T₁ T₂ m) = m := by
  change T₁.symm (T₂.symm (T₂ (T₁ m))) = m
  simp

/-- Message-level `messageEncrypt` inverts `messageDecrypt`. -/
@[simp]
theorem messageEncrypt_messageDecrypt (T₁ T₂ : Equiv.Perm (List α)) (c : List α) :
    messageEncrypt T₁ T₂ (messageDecrypt T₁ T₂ c) = c := by
  change T₂ (T₁ (T₁.symm (T₂.symm c))) = c
  simp

/-- Message-level encryption is bijective on $\mathcal{A}^*$. -/
theorem messageEncrypt_bijective (T₁ T₂ : Equiv.Perm (List α)) :
    Function.Bijective (messageEncrypt T₁ T₂) :=
  (T₁.trans T₂).bijective

/-- Message-level encryption is injective on $\mathcal{A}^*$. -/
theorem messageEncrypt_injective (T₁ T₂ : Equiv.Perm (List α)) :
    Function.Injective (messageEncrypt T₁ T₂) :=
  (T₁.trans T₂).injective

end MessageLayer

section KleinBottleAction

/-- Orientation-reversing glide reflection $(x, y) \mapsto (x + 1, -y)$ on the finite discrete
Klein-bottle grid $\mathbb{Z}/2m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$. -/
def kleinGlide (m n : ℕ) : Equiv.Perm (ZMod (2 * m) × ZMod n) where
  toFun p := (p.1 + 1, -p.2)
  invFun p := (p.1 - 1, -p.2)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp

/-- Vertical modular translation $(x, y) \mapsto (x, y + 1)$ on the finite discrete Klein-bottle
grid $\mathbb{Z}/2m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$. -/
def kleinShift (m n : ℕ) : Equiv.Perm (ZMod (2 * m) × ZMod n) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp

/-- Action of `kleinGlide` on a grid coordinate pair. -/
theorem kleinGlide_apply (m n : ℕ) (p : ZMod (2 * m) × ZMod n) :
    kleinGlide m n p = (p.1 + 1, -p.2) := by
  rfl

/-- Inverse action of `kleinGlide` on a grid coordinate pair. -/
theorem kleinGlide_symm_apply (m n : ℕ) (p : ZMod (2 * m) × ZMod n) :
    (kleinGlide m n).symm p = (p.1 - 1, -p.2) := by
  rfl

/-- Action of `kleinShift` on a grid coordinate pair. -/
theorem kleinShift_apply (m n : ℕ) (p : ZMod (2 * m) × ZMod n) :
    kleinShift m n p = (p.1, p.2 + 1) := by
  rfl

/-- Inverse action of `kleinShift` on a grid coordinate pair. -/
theorem kleinShift_symm_apply (m n : ℕ) (p : ZMod (2 * m) × ZMod n) :
    (kleinShift m n).symm p = (p.1, p.2 - 1) := by
  rfl

/-- The discrete glide reflection and shift satisfy the Klein bottle fundamental-group relation
$a b a^{-1} b = 1$. -/
theorem klein_group_relation (m n : ℕ) :
    kleinGlide m n * kleinShift m n * (kleinGlide m n)⁻¹ * kleinShift m n = 1 := by
  ext ⟨x, y⟩
  · change ((x - 1) + 1) = x
    ring
  · change -(-(y + 1) + 1) = y
    ring

/-- For $n \ge 3$, the Klein bottle grid generators do not commute: $a b \ne b a$. -/
theorem klein_nonabelian {m n : ℕ} (hn : 3 ≤ n) :
    kleinGlide m n * kleinShift m n ≠ kleinShift m n * kleinGlide m n := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (ZMod (2 * m) × ZMod n) ↦ (σ (0, 0)).2) h
  change (-((0 : ZMod n) + 1) : ZMod n) = -(0 : ZMod n) + 1 at h0
  have htwo : (2 : ZMod n) = 0 := by
    have h1 : (-1 : ZMod n) = 1 := by simpa using h0
    calc
      (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h1]
      _ = 0 := by ring
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using htwo)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Parameterized Klein-bottle twist permutation $a^r b^s$ on
$\mathbb{Z}/2m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$. -/
def kleinTwist (m n r s : ℕ) : Equiv.Perm (ZMod (2 * m) × ZMod n) :=
  kleinGlide m n ^ r * kleinShift m n ^ s

/-- Explicit action of the power `kleinShift m n ^ s`. -/
theorem kleinShift_pow_apply (m n s : ℕ) (p : ZMod (2 * m) × ZMod n) :
    (kleinShift m n ^ s) p = (p.1, p.2 + (s : ZMod n)) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext
    · rfl
    · change p.2 + (s : ZMod n) + 1 = p.2 + ((s + 1 : ℕ) : ZMod n)
      push_cast
      ring

/-- Explicit action of the power `kleinGlide m n ^ r`. -/
theorem kleinGlide_pow_apply (m n r : ℕ) (p : ZMod (2 * m) × ZMod n) :
    (kleinGlide m n ^ r) p = (p.1 + (r : ZMod (2 * m)), (-1 : ZMod n) ^ r * p.2) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext
    · change p.1 + (r : ZMod (2 * m)) + 1 = p.1 + ((r + 1 : ℕ) : ZMod (2 * m))
      push_cast
      ring
    · change -((-1 : ZMod n) ^ r * p.2) = (-1 : ZMod n) ^ (r + 1) * p.2
      rw [pow_succ']
      ring

/-- Closed-form action of `kleinTwist m n r s` on a grid point $(x, y)$. -/
theorem kleinTwist_apply (m n r s : ℕ) (p : ZMod (2 * m) × ZMod n) :
    kleinTwist m n r s p =
      (p.1 + (r : ZMod (2 * m)), (-1 : ZMod n) ^ r * (p.2 + (s : ZMod n))) := by
  change (kleinGlide m n ^ r * kleinShift m n ^ s) p = _
  rw [Equiv.Perm.mul_apply, kleinShift_pow_apply, kleinGlide_pow_apply]

end KleinBottleAction

section PositionDependentTwist

private theorem mapIdx_mapIdx {α β γ : Type*} (f : ℕ → α → β) (g : ℕ → β → γ) (l : List α) :
    (l.mapIdx f).mapIdx g = l.mapIdx (fun i a ↦ g i (f i a)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem mapIdx_id_fn {α : Type*} (l : List α) :
    l.mapIdx (fun _ a ↦ a) = l := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- Concrete position-dependent modular-shift and reversal twist on `List (ZMod n)`,
instantiating the modular shifting, reversal, and position-dependent character scrambling
described in `main.tex:215`. -/
def posShiftTwist (n : ℕ) (k s : ZMod n) : Equiv.Perm (List (ZMod n)) where
  toFun l := (l.mapIdx (fun i c ↦ c + k + (i : ZMod n) * s)).reverse
  invFun l := l.reverse.mapIdx (fun i c ↦ c - k - (i : ZMod n) * s)
  left_inv l := by
    dsimp only
    rw [List.reverse_reverse, mapIdx_mapIdx]
    have hfn : (fun (i : ℕ) (c : ZMod n) ↦ c + k + (i : ZMod n) * s - k - (i : ZMod n) * s) =
        (fun _ c ↦ c) := by
      funext i c
      ring
    rw [hfn, mapIdx_id_fn]
  right_inv l := by
    dsimp only
    rw [mapIdx_mapIdx]
    have hfn : (fun (i : ℕ) (c : ZMod n) ↦ c - k - (i : ZMod n) * s + k + (i : ZMod n) * s) =
        (fun _ c ↦ c) := by
      funext i c
      ring
    rw [hfn, mapIdx_id_fn, List.reverse_reverse]

/-- `posShiftTwist` preserves message length. -/
@[simp]
theorem posShiftTwist_length (n : ℕ) (k s : ZMod n) (l : List (ZMod n)) :
    (posShiftTwist n k s l).length = l.length := by
  change ((l.mapIdx (fun i c ↦ c + k + (i : ZMod n) * s)).reverse).length = l.length
  simp

/-- Action of `posShiftTwist` on a 2-symbol constant message `[0, 0]`. -/
theorem posShiftTwist_pair_zero (n : ℕ) (k s : ZMod n) :
    posShiftTwist n k s [0, 0] = [k + s, k] := by
  change (([0, 0] : List (ZMod n)).mapIdx (fun i c ↦ c + k + (i : ZMod n) * s)).reverse =
    [k + s, k]
  simp [List.mapIdx, List.mapIdx.go]

/-- Whenever the positional step `s : ZMod n` is nonzero, `posShiftTwist n k s` is genuinely
position-dependent and cannot be realized as any symbol-wise map `List.map f`. -/
theorem posShiftTwist_not_symbolwise {n : ℕ} {k s : ZMod n} (hs : s ≠ 0) :
    ∀ f : ZMod n → ZMod n, posShiftTwist n k s ≠ (List.map f : List (ZMod n) → List (ZMod n)) := by
  intro f h
  have hpair := congrArg (fun g : List (ZMod n) → List (ZMod n) ↦ g [0, 0]) h
  rw [posShiftTwist_pair_zero] at hpair
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpair
  have heq : k + s = k := hpair.1.trans hpair.2.symm
  have hs0 : s = 0 := by
    calc
      s = (k + s) - k := by ring
      _ = k - k := by rw [heq]
      _ = 0 := by ring
  exact hs hs0

end PositionDependentTwist

end Papers.arxiv_2507_21097

end
