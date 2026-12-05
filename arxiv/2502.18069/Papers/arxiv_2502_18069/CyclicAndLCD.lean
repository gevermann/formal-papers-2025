module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.Duality

/-!
# Cyclic and LCD Codes over $H_{23}$ and $H_{32}$

This module formalizes Section 4.2 (Cyclic codes) and Section 4.3 (LCD codes) of Altaf Alshuhail,
Rowena Alma Betty, and Lucky Galvez, *Duality of Codes over Non-unital Rings of Order Six*
(`arXiv:2502.18069v1`).

For $z \in \{23, 32\}$, an $H_z$-code $\mathcal{C}$ of length $n$ is *cyclic* if it is closed under
the right cyclic coordinate shift $(c_0, \ldots, c_{n-1}) \mapsto (c_{n-1}, c_0, \ldots, c_{n-2})$,
and *linear with complementary dual* (*LCD*) if
$\mathcal{C} \cap \mathcal{C}^\perp = \{\mathbf{0}\}$.
Using the canonical decomposition $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$, we
characterize cyclic codes, duals of cyclic codes, cyclic quasi self-dual (QSD) codes, LCD codes,
and cyclic LCD codes over $H_{23}$ and $H_{32}$ in terms of their binary and ternary component
codes $\mathcal{C}_a$ and $\mathcal{C}_b$.

## Main declarations

* `Papers.arxiv_2502_18069.cyclicShiftWord`: right cyclic coordinate shift on words in
  `Fin n → R`, together with coordinate evaluation lemmas and compatibility with `H23`/`H32`
  projections and embeddings.
* `Papers.arxiv_2502_18069.H23Code.IsCyclic`, `Papers.arxiv_2502_18069.H32Code.IsCyclic`:
  cyclic codes of length $n$ over $H_{23}$ and $H_{32}$.
* `Papers.arxiv_2502_18069.H23Code.isCyclic_iff_parts`,
  `Papers.arxiv_2502_18069.H32Code.isCyclic_iff_parts`,
  `Papers.arxiv_2502_18069.H23Code.isCyclic_fromParts_iff`,
  `Papers.arxiv_2502_18069.H32Code.isCyclic_fromParts_iff`:
  $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is cyclic if and only if $\mathcal{C}_a$
  and $\mathcal{C}_b$ are both cyclic.
* `Papers.arxiv_2502_18069.H23Code.IsCyclic.dual`,
  `Papers.arxiv_2502_18069.H32Code.IsCyclic.dual`: the dual of a cyclic code over $H_{23}$ or
  $H_{32}$ is cyclic.
* `Papers.arxiv_2502_18069.H23Code.isCyclic_of_isQSD_iff`,
  `Papers.arxiv_2502_18069.H23Code.isQSD_and_isCyclic_iff`,
  `Papers.arxiv_2502_18069.H32Code.isCyclic_of_isQSD_iff`,
  `Papers.arxiv_2502_18069.H32Code.isQSD_and_isCyclic_iff`: component characterization of cyclic
  QSD codes over $H_{23}$ and $H_{32}$.
* `Papers.arxiv_2502_18069.H23Code.IsLCD`, `Papers.arxiv_2502_18069.H32Code.IsLCD`: linear
  codes with complementary dual ($\mathcal{C} \cap \mathcal{C}^\perp = \{\mathbf{0}\}$) over
  $H_{23}$ and $H_{32}$.
* `Papers.arxiv_2502_18069.H23Code.isLCD_iff`,
  `Papers.arxiv_2502_18069.H23Code.isLCD_iff_isLCD_and_isNice`,
  `Papers.arxiv_2502_18069.H32Code.isLCD_iff`,
  `Papers.arxiv_2502_18069.H32Code.isLCD_iff_isNice_and_isLCD`: characterization of LCD codes
  over $H_{23}$ and $H_{32}$ in terms of $\mathcal{C}_a$, $\mathcal{C}_b$, and nice codes.
* `Papers.arxiv_2502_18069.H23Code.isLCD_of_isCyclic_iff`,
  `Papers.arxiv_2502_18069.H23Code.isCyclic_and_isLCD_iff`,
  `Papers.arxiv_2502_18069.H32Code.isLCD_of_isCyclic_iff`,
  `Papers.arxiv_2502_18069.H32Code.isCyclic_and_isLCD_iff`: component characterization of cyclic
  LCD codes over $H_{23}$ and $H_{32}$.

## Source correspondence

* Section 4.2 (Cyclic codes):
  * Theorem 4.9: `H23Code.isCyclic_iff_parts`,
    `H23Code.isCyclic_fromParts_iff`, `H32Code.isCyclic_iff_parts`,
    `H32Code.isCyclic_fromParts_iff`.
  * Corollary 4.10 (unlabelled corollary, line 516): `H23Code.IsCyclic.dual`,
    `H32Code.IsCyclic.dual`.
  * Corollary 4.11: `H23Code.isCyclic_of_isQSD_iff`,
    `H23Code.isQSD_and_isCyclic_iff`, `H32Code.isCyclic_of_isQSD_iff`,
    `H32Code.isQSD_and_isCyclic_iff`.
* Section 4.3 (LCD codes):
  * Theorem 4.12: `H23Code.isLCD_iff`, `H23Code.isLCD_iff_isLCD_and_isNice`,
    `H23Code.IsLCD.isNice`, `H32Code.isLCD_iff`, `H32Code.isLCD_iff_isNice_and_isLCD`,
    `H32Code.IsLCD.isNice`.
  * Corollary 4.13: `H23Code.isLCD_of_isCyclic_iff`,
    `H23Code.isCyclic_and_isLCD_iff`, `H32Code.isLCD_of_isCyclic_iff`,
    `H32Code.isCyclic_and_isLCD_iff`.

## Formalization Notes

None in Sections 4.2 and 4.3.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

/-! ### Section 4.2: Right cyclic coordinate shift on words -/

/-- The right cyclic coordinate shift on length-$n$ words over any alphabet $R$, sending
$(c_0, c_1, \ldots, c_{n-1})$ to $(c_{n-1}, c_0, \ldots, c_{n-2})$ via
`(TauCeti.cyclicShiftPerm n).symm`. -/
def cyclicShiftWord {R : Type*} (n : ℕ) (c : Fin n → R) : Fin n → R :=
  fun i ↦ c ((TauCeti.cyclicShiftPerm n).symm i)

/-- Defining equation for `cyclicShiftWord`. -/
theorem cyclicShiftWord_def {R : Type*} (n : ℕ) (c : Fin n → R) :
    cyclicShiftWord n c = fun i ↦ c ((TauCeti.cyclicShiftPerm n).symm i) :=
  rfl

/-- Coordinate evaluation of `cyclicShiftWord n c` at index `i : Fin n`. -/
@[simp, grind =]
theorem cyclicShiftWord_apply {R : Type*} (n : ℕ) (c : Fin n → R) (i : Fin n) :
    cyclicShiftWord n c i = c ((TauCeti.cyclicShiftPerm n).symm i) :=
  rfl

/-- At coordinate `0`, `cyclicShiftWord (m + 1) c` evaluates to the last coordinate
`c (Fin.last m)`. -/
theorem cyclicShiftWord_zero_coord {R : Type*} {m : ℕ} (c : Fin (m + 1) → R) :
    cyclicShiftWord (m + 1) c 0 = c (Fin.last m) := by
  simp

/-- At coordinate `i.succ`, `cyclicShiftWord (m + 1) c` evaluates to the preceding coordinate
`c i.castSucc`. -/
theorem cyclicShiftWord_succ_coord {R : Type*} {m : ℕ} (c : Fin (m + 1) → R) (i : Fin m) :
    cyclicShiftWord (m + 1) c i.succ = c i.castSucc := by
  simp

/-- Over any semiring $R$, `cyclicShiftWord n` agrees with the linear endomorphism
`TauCeti.cyclicShift R n`. -/
theorem cyclicShiftWord_eq_cyclicShift {R : Type*} [Semiring R] (n : ℕ) (c : Fin n → R) :
    cyclicShiftWord n c = TauCeti.cyclicShift R n c :=
  rfl

namespace H23

/-- Projecting a cyclically shifted word in $H_{23}^n$ to `aPart` commutes with
`TauCeti.cyclicShift (ZMod 2) n`. -/
theorem aPart_cyclicShiftWord {n : ℕ} (c : Fin n → H23) :
    (fun i ↦ (cyclicShiftWord n c i).aPart) =
      TauCeti.cyclicShift (ZMod 2) n (fun i ↦ (c i).aPart) :=
  rfl

/-- Projecting a cyclically shifted word in $H_{23}^n$ to `bPart` commutes with
`TauCeti.cyclicShift (ZMod 3) n`. -/
theorem bPart_cyclicShiftWord {n : ℕ} (c : Fin n → H23) :
    (fun i ↦ (cyclicShiftWord n c i).bPart) =
      TauCeti.cyclicShift (ZMod 3) n (fun i ↦ (c i).bPart) :=
  rfl

/-- Embedding a binary word into $H_{23}^n$ via `H23.ofF2` commutes with the cyclic shift. -/
theorem cyclicShiftWord_ofF2 {n : ℕ} (x : Fin n → ZMod 2) :
    cyclicShiftWord n (fun i ↦ ofF2 (x i)) =
      fun i ↦ ofF2 (TauCeti.cyclicShift (ZMod 2) n x i) :=
  rfl

/-- Embedding a ternary word into $H_{23}^n$ via `H23.ofF3` commutes with the cyclic shift. -/
theorem cyclicShiftWord_ofF3 {n : ℕ} (y : Fin n → ZMod 3) :
    cyclicShiftWord n (fun i ↦ ofF3 (y i)) =
      fun i ↦ ofF3 (TauCeti.cyclicShift (ZMod 3) n y i) :=
  rfl

end H23

namespace H32

/-- Projecting a cyclically shifted word in $H_{32}^n$ to `aPart` commutes with
`TauCeti.cyclicShift (ZMod 2) n`. -/
theorem aPart_cyclicShiftWord {n : ℕ} (c : Fin n → H32) :
    (fun i ↦ (cyclicShiftWord n c i).aPart) =
      TauCeti.cyclicShift (ZMod 2) n (fun i ↦ (c i).aPart) :=
  rfl

/-- Projecting a cyclically shifted word in $H_{32}^n$ to `bPart` commutes with
`TauCeti.cyclicShift (ZMod 3) n`. -/
theorem bPart_cyclicShiftWord {n : ℕ} (c : Fin n → H32) :
    (fun i ↦ (cyclicShiftWord n c i).bPart) =
      TauCeti.cyclicShift (ZMod 3) n (fun i ↦ (c i).bPart) :=
  rfl

/-- Embedding a binary word into $H_{32}^n$ via `H32.ofF2` commutes with the cyclic shift. -/
theorem cyclicShiftWord_ofF2 {n : ℕ} (x : Fin n → ZMod 2) :
    cyclicShiftWord n (fun i ↦ ofF2 (x i)) =
      fun i ↦ ofF2 (TauCeti.cyclicShift (ZMod 2) n x i) :=
  rfl

/-- Embedding a ternary word into $H_{32}^n$ via `H32.ofF3` commutes with the cyclic shift. -/
theorem cyclicShiftWord_ofF3 {n : ℕ} (y : Fin n → ZMod 3) :
    cyclicShiftWord n (fun i ↦ ofF3 (y i)) =
      fun i ↦ ofF3 (TauCeti.cyclicShift (ZMod 3) n y i) :=
  rfl

end H32

/-! ### Section 4.2: Cyclic codes over $H_{23}$ -/

namespace H23Code

variable {n : ℕ}

/-- An $H_{23}$-code $\mathcal{C}$ of length $n$ is *cyclic* if it is closed under the right cyclic
coordinate shift `cyclicShiftWord n`. -/
def IsCyclic (C : H23Code n) : Prop :=
  ∀ c ∈ C, cyclicShiftWord n c ∈ C

/-- Definitional unfolding of `H23Code.IsCyclic`. -/
theorem isCyclic_def (C : H23Code n) :
    C.IsCyclic ↔ ∀ c ∈ C, cyclicShiftWord n c ∈ C :=
  Iff.rfl

/-- Simp unfolding of `H23Code.IsCyclic` to closure under `cyclicShiftWord n`. -/
@[simp, grind =]
theorem isCyclic_iff {C : H23Code n} :
    C.IsCyclic ↔ ∀ c ∈ C, cyclicShiftWord n c ∈ C :=
  Iff.rfl

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is cyclic
if and only if its binary part $\mathcal{C}_a$ and its ternary part $\mathcal{C}_b$ are both cyclic
codes. -/
theorem isCyclic_iff_parts (C : H23Code n) :
    C.IsCyclic ↔ TauCeti.IsCyclicCode C.binaryPart ∧ TauCeti.IsCyclicCode C.ternaryPart := by
  refine ⟨fun hC ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hCa, hCb⟩ c hc ↦ ?_⟩
  · rw [mem_binaryPart] at hx ⊢
    exact H23.cyclicShiftWord_ofF2 x ▸ hC _ hx
  · rw [mem_ternaryPart] at hy ⊢
    exact H23.cyclicShiftWord_ofF3 y ▸ hC _ hy
  · rw [mem_iff_aPart_mem_and_bPart_mem] at hc ⊢
    exact ⟨H23.aPart_cyclicShiftWord c ▸ hCa _ hc.1, H23.bPart_cyclicShiftWord c ▸ hCb _ hc.2⟩

/-- The direct-sum $H_{23}$-code `fromParts Ca Cb` is cyclic if and only if `Ca` and `Cb` are both
cyclic codes. -/
theorem isCyclic_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} :
    (fromParts Ca Cb).IsCyclic ↔ TauCeti.IsCyclicCode Ca ∧ TauCeti.IsCyclicCode Cb := by
  rw [isCyclic_iff_parts, binaryPart_fromParts, ternaryPart_fromParts]

/-- If $\mathcal{C}$ is a cyclic code over $H_{23}$, then its dual code $\mathcal{C}^\perp$ is also
cyclic. -/
theorem IsCyclic.dual {C : H23Code n} (hC : C.IsCyclic) : C.dual.IsCyclic := by
  rw [isCyclic_iff_parts] at hC ⊢
  rw [binaryPart_dual, ternaryPart_dual]
  exact ⟨hC.1.euclideanDual, TauCeti.isCyclicCode_top n⟩

/-- A quasi self-dual (QSD) code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ over
$H_{23}$ is cyclic if and only if $\mathcal{C}_a$ is a binary cyclic self-dual code and
$\mathcal{C}_b$ is a ternary cyclic $[n, n/2]$-code. -/
theorem isCyclic_of_isQSD_iff {C : H23Code n} (hQSD : C.IsQSD) :
    C.IsCyclic ↔
      (TauCeti.IsCyclicCode C.binaryPart ∧ C.binaryPart.IsSelfDual) ∧
        (TauCeti.IsCyclicCode C.ternaryPart ∧ Module.finrank (ZMod 3) C.ternaryPart = n / 2) := by
  obtain ⟨hCa, hCb⟩ := (isQSD_iff C).mp hQSD
  rw [isCyclic_iff_parts]
  exact ⟨fun ⟨hC1, hC2⟩ ↦ ⟨⟨hC1, hCa⟩, ⟨hC2, hCb⟩⟩, fun ⟨⟨hC1, _⟩, ⟨hC2, _⟩⟩ ↦ ⟨hC1, hC2⟩⟩

/-- Combined characterization of cyclic QSD codes over $H_{23}$: an $H_{23}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is both QSD and cyclic if and
only if $\mathcal{C}_a$ is a binary cyclic self-dual code and $\mathcal{C}_b$ is a ternary cyclic
$[n, n/2]$-code. -/
theorem isQSD_and_isCyclic_iff (C : H23Code n) :
    C.IsQSD ∧ C.IsCyclic ↔
      (TauCeti.IsCyclicCode C.binaryPart ∧ C.binaryPart.IsSelfDual) ∧
        (TauCeti.IsCyclicCode C.ternaryPart ∧ Module.finrank (ZMod 3) C.ternaryPart = n / 2) := by
  rw [isQSD_iff, isCyclic_iff_parts]
  tauto

end H23Code

/-! ### Section 4.2: Cyclic codes over $H_{32}$ -/

namespace H32Code

variable {n : ℕ}

/-- An $H_{32}$-code $\mathcal{C}$ of length $n$ is *cyclic* if it is closed under the right cyclic
coordinate shift `cyclicShiftWord n`. -/
def IsCyclic (C : H32Code n) : Prop :=
  ∀ c ∈ C, cyclicShiftWord n c ∈ C

/-- Definitional unfolding of `H32Code.IsCyclic`. -/
theorem isCyclic_def (C : H32Code n) :
    C.IsCyclic ↔ ∀ c ∈ C, cyclicShiftWord n c ∈ C :=
  Iff.rfl

/-- Simp unfolding of `H32Code.IsCyclic` to closure under `cyclicShiftWord n`. -/
@[simp, grind =]
theorem isCyclic_iff {C : H32Code n} :
    C.IsCyclic ↔ ∀ c ∈ C, cyclicShiftWord n c ∈ C :=
  Iff.rfl

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is cyclic
if and only if its binary part $\mathcal{C}_a$ and its ternary part $\mathcal{C}_b$ are both cyclic
codes. -/
theorem isCyclic_iff_parts (C : H32Code n) :
    C.IsCyclic ↔ TauCeti.IsCyclicCode C.binaryPart ∧ TauCeti.IsCyclicCode C.ternaryPart := by
  refine ⟨fun hC ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hCa, hCb⟩ c hc ↦ ?_⟩
  · rw [mem_binaryPart] at hx ⊢
    exact H32.cyclicShiftWord_ofF2 x ▸ hC _ hx
  · rw [mem_ternaryPart] at hy ⊢
    exact H32.cyclicShiftWord_ofF3 y ▸ hC _ hy
  · rw [mem_iff_aPart_mem_and_bPart_mem] at hc ⊢
    exact ⟨H32.aPart_cyclicShiftWord c ▸ hCa _ hc.1, H32.bPart_cyclicShiftWord c ▸ hCb _ hc.2⟩

/-- The direct-sum $H_{32}$-code `fromParts Ca Cb` is cyclic if and only if `Ca` and `Cb` are both
cyclic codes. -/
theorem isCyclic_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} :
    (fromParts Ca Cb).IsCyclic ↔ TauCeti.IsCyclicCode Ca ∧ TauCeti.IsCyclicCode Cb := by
  rw [isCyclic_iff_parts, binaryPart_fromParts, ternaryPart_fromParts]

/-- If $\mathcal{C}$ is a cyclic code over $H_{32}$, then its dual code $\mathcal{C}^\perp$ is also
cyclic. -/
theorem IsCyclic.dual {C : H32Code n} (hC : C.IsCyclic) : C.dual.IsCyclic := by
  rw [isCyclic_iff_parts] at hC ⊢
  rw [binaryPart_dual, ternaryPart_dual]
  exact ⟨TauCeti.isCyclicCode_top n, hC.2.euclideanDual⟩

/-- A quasi self-dual (QSD) code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ over
$H_{32}$ is cyclic if and only if $\mathcal{C}_a$ is a binary cyclic $[n, n/2]$-code and
$\mathcal{C}_b$ is a ternary cyclic self-dual code. -/
theorem isCyclic_of_isQSD_iff {C : H32Code n} (hQSD : C.IsQSD) :
    C.IsCyclic ↔
      (TauCeti.IsCyclicCode C.binaryPart ∧ Module.finrank (ZMod 2) C.binaryPart = n / 2) ∧
        (TauCeti.IsCyclicCode C.ternaryPart ∧ C.ternaryPart.IsSelfDual) := by
  obtain ⟨hCa, hCb⟩ := (isQSD_iff C).mp hQSD
  rw [isCyclic_iff_parts]
  exact ⟨fun ⟨hC1, hC2⟩ ↦ ⟨⟨hC1, hCa⟩, ⟨hC2, hCb⟩⟩, fun ⟨⟨hC1, _⟩, ⟨hC2, _⟩⟩ ↦ ⟨hC1, hC2⟩⟩

/-- Combined characterization of cyclic QSD codes over $H_{32}$: an $H_{32}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ of length $n$ is both QSD and cyclic if and
only if $\mathcal{C}_a$ is a binary cyclic $[n, n/2]$-code and $\mathcal{C}_b$ is a ternary cyclic
self-dual code. -/
theorem isQSD_and_isCyclic_iff (C : H32Code n) :
    C.IsQSD ∧ C.IsCyclic ↔
      (TauCeti.IsCyclicCode C.binaryPart ∧ Module.finrank (ZMod 2) C.binaryPart = n / 2) ∧
        (TauCeti.IsCyclicCode C.ternaryPart ∧ C.ternaryPart.IsSelfDual) := by
  rw [isQSD_iff, isCyclic_iff_parts]
  tauto

end H32Code

/-! ### Section 4.3: LCD codes over $H_{23}$ -/

namespace H23Code

variable {n : ℕ}

/-- An $H_{23}$-code $\mathcal{C}$ is *linear with complementary dual* (*LCD*) if
$\mathcal{C} \cap \mathcal{C}^\perp = \{\mathbf{0}\}$. -/
def IsLCD (C : H23Code n) : Prop :=
  C ⊓ C.dual = ⊥

/-- Definitional unfolding of `H23Code.IsLCD`. -/
theorem isLCD_def (C : H23Code n) :
    C.IsLCD ↔ C ⊓ C.dual = ⊥ :=
  Iff.rfl

/-- Elementwise characterization of `H23Code.IsLCD`: $\mathcal{C}$ is LCD if and only if
$\mathbf{0}$ is the only codeword belonging to both $\mathcal{C}$ and $\mathcal{C}^\perp$. -/
theorem isLCD_iff_forall (C : H23Code n) :
    C.IsLCD ↔ ∀ x ∈ C, x ∈ C.dual → x = 0 := by
  rw [isLCD_def, SetLike.ext_iff]
  simp only [mem_inf, mem_bot]
  exact ⟨fun h x hx hdual ↦ (h x).mp ⟨hx, hdual⟩,
    fun h x ↦ ⟨fun ⟨hx, hdual⟩ ↦ h x hx hdual, fun hx0 ↦ hx0 ▸ ⟨C.zero_mem, C.dual.zero_mem⟩⟩⟩

/-- An $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is LCD if and only if
$\mathcal{C}_a$ is a binary LCD code and $\mathcal{C}_b = \{\mathbf{0}\}$. -/
theorem isLCD_iff (C : H23Code n) :
    C.IsLCD ↔ C.binaryPart.IsLCD ∧ C.ternaryPart = ⊥ := by
  rw [isLCD_def, eq_bot_iff_parts, binaryPart_inf, binaryPart_dual,
    ← Submodule.isLCD_iff_inf_eq_bot, ternaryPart_inf, ternaryPart_dual, inf_top_eq]

/-- The direct-sum $H_{23}$-code `fromParts Ca Cb` is LCD if and only if `Ca` is a binary LCD code
and `Cb = ⊥`. -/
theorem isLCD_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} :
    (fromParts Ca Cb).IsLCD ↔ Ca.IsLCD ∧ Cb = ⊥ := by
  rw [isLCD_iff, binaryPart_fromParts, ternaryPart_fromParts]

/-- Since an $H_{23}$-code $\mathcal{C}$ is nice if and only if $\mathcal{C}_b = \{\mathbf{0}\}$,
$\mathcal{C}$ is LCD if and only if $\mathcal{C}_a$ is LCD and $\mathcal{C}$ is nice. -/
theorem isLCD_iff_isLCD_and_isNice (C : H23Code n) :
    C.IsLCD ↔ C.binaryPart.IsLCD ∧ C.IsNice := by
  rw [isLCD_iff, isNice_iff]

/-- Every LCD code over $H_{23}$ is nice ($|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 6^n$). -/
theorem IsLCD.isNice {C : H23Code n} (hC : C.IsLCD) : C.IsNice :=
  ((isLCD_iff_isLCD_and_isNice C).mp hC).2

/-- A cyclic $H_{23}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is LCD if and
only if $\mathcal{C}_a$ is a binary LCD cyclic code and $\mathcal{C}_b = \{\mathbf{0}\}$. -/
theorem isLCD_of_isCyclic_iff {C : H23Code n} (hC : C.IsCyclic) :
    C.IsLCD ↔ (C.binaryPart.IsLCD ∧ TauCeti.IsCyclicCode C.binaryPart) ∧ C.ternaryPart = ⊥ := by
  have hCa := ((isCyclic_iff_parts C).mp hC).1
  rw [isLCD_iff]
  exact ⟨fun ⟨hLCD, hCb⟩ ↦ ⟨⟨hLCD, hCa⟩, hCb⟩, fun ⟨⟨hLCD, _⟩, hCb⟩ ↦ ⟨hLCD, hCb⟩⟩

/-- Combined characterization of cyclic LCD codes over $H_{23}$: an $H_{23}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is both cyclic and LCD if and only if
$\mathcal{C}_a$ is a binary LCD cyclic code and $\mathcal{C}_b = \{\mathbf{0}\}$. -/
theorem isCyclic_and_isLCD_iff (C : H23Code n) :
    C.IsCyclic ∧ C.IsLCD ↔
      (C.binaryPart.IsLCD ∧ TauCeti.IsCyclicCode C.binaryPart) ∧ C.ternaryPart = ⊥ := by
  rw [isCyclic_iff_parts, isLCD_iff]
  refine ⟨fun ⟨⟨hC1, _⟩, hLCD, hCb⟩ ↦ ⟨⟨hLCD, hC1⟩, hCb⟩,
    fun ⟨⟨hLCD, hC1⟩, hCb⟩ ↦ ⟨⟨hC1, hCb ▸ TauCeti.isCyclicCode_bot n⟩, hLCD, hCb⟩⟩

end H23Code

/-! ### Section 4.3: LCD codes over $H_{32}$ -/

namespace H32Code

variable {n : ℕ}

/-- An $H_{32}$-code $\mathcal{C}$ is *linear with complementary dual* (*LCD*) if
$\mathcal{C} \cap \mathcal{C}^\perp = \{\mathbf{0}\}$. -/
def IsLCD (C : H32Code n) : Prop :=
  C ⊓ C.dual = ⊥

/-- Definitional unfolding of `H32Code.IsLCD`. -/
theorem isLCD_def (C : H32Code n) :
    C.IsLCD ↔ C ⊓ C.dual = ⊥ :=
  Iff.rfl

/-- Elementwise characterization of `H32Code.IsLCD`: $\mathcal{C}$ is LCD if and only if
$\mathbf{0}$ is the only codeword belonging to both $\mathcal{C}$ and $\mathcal{C}^\perp$. -/
theorem isLCD_iff_forall (C : H32Code n) :
    C.IsLCD ↔ ∀ x ∈ C, x ∈ C.dual → x = 0 := by
  rw [isLCD_def, SetLike.ext_iff]
  simp only [mem_inf, mem_bot]
  exact ⟨fun h x hx hdual ↦ (h x).mp ⟨hx, hdual⟩,
    fun h x ↦ ⟨fun ⟨hx, hdual⟩ ↦ h x hx hdual, fun hx0 ↦ hx0 ▸ ⟨C.zero_mem, C.dual.zero_mem⟩⟩⟩

/-- An $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is LCD if and only if
$\mathcal{C}_a = \{\mathbf{0}\}$ and $\mathcal{C}_b$ is a ternary LCD code. -/
theorem isLCD_iff (C : H32Code n) :
    C.IsLCD ↔ C.binaryPart = ⊥ ∧ C.ternaryPart.IsLCD := by
  rw [isLCD_def, eq_bot_iff_parts, binaryPart_inf, binaryPart_dual, inf_top_eq,
    ternaryPart_inf, ternaryPart_dual, ← Submodule.isLCD_iff_inf_eq_bot]

/-- The direct-sum $H_{32}$-code `fromParts Ca Cb` is LCD if and only if `Ca = ⊥` and `Cb` is a
ternary LCD code. -/
theorem isLCD_fromParts_iff {Ca : BinaryCode n} {Cb : TernaryCode n} :
    (fromParts Ca Cb).IsLCD ↔ Ca = ⊥ ∧ Cb.IsLCD := by
  rw [isLCD_iff, binaryPart_fromParts, ternaryPart_fromParts]

/-- Since an $H_{32}$-code $\mathcal{C}$ is nice if and only if $\mathcal{C}_a = \{\mathbf{0}\}$,
$\mathcal{C}$ is LCD if and only if $\mathcal{C}$ is nice and $\mathcal{C}_b$ is LCD. -/
theorem isLCD_iff_isNice_and_isLCD (C : H32Code n) :
    C.IsLCD ↔ C.IsNice ∧ C.ternaryPart.IsLCD := by
  rw [isLCD_iff, isNice_iff]

/-- Every LCD code over $H_{32}$ is nice ($|\mathcal{C}| \cdot |\mathcal{C}^\perp| = 6^n$). -/
theorem IsLCD.isNice {C : H32Code n} (hC : C.IsLCD) : C.IsNice :=
  ((isLCD_iff_isNice_and_isLCD C).mp hC).1

/-- A cyclic $H_{32}$-code $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is LCD if and
only if $\mathcal{C}_a = \{\mathbf{0}\}$ and $\mathcal{C}_b$ is a ternary LCD cyclic code. -/
theorem isLCD_of_isCyclic_iff {C : H32Code n} (hC : C.IsCyclic) :
    C.IsLCD ↔ C.binaryPart = ⊥ ∧ (C.ternaryPart.IsLCD ∧ TauCeti.IsCyclicCode C.ternaryPart) := by
  have hCb := ((isCyclic_iff_parts C).mp hC).2
  rw [isLCD_iff]
  exact ⟨fun ⟨hCa, hLCD⟩ ↦ ⟨hCa, ⟨hLCD, hCb⟩⟩, fun ⟨hCa, ⟨hLCD, _⟩⟩ ↦ ⟨hCa, hLCD⟩⟩

/-- Combined characterization of cyclic LCD codes over $H_{32}$: an $H_{32}$-code
$\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$ is both cyclic and LCD if and only if
$\mathcal{C}_a = \{\mathbf{0}\}$ and $\mathcal{C}_b$ is a ternary LCD cyclic code. -/
theorem isCyclic_and_isLCD_iff (C : H32Code n) :
    C.IsCyclic ∧ C.IsLCD ↔
      C.binaryPart = ⊥ ∧ (C.ternaryPart.IsLCD ∧ TauCeti.IsCyclicCode C.ternaryPart) := by
  rw [isCyclic_iff_parts, isLCD_iff]
  refine ⟨fun ⟨⟨_, hC2⟩, hCa, hLCD⟩ ↦ ⟨hCa, ⟨hLCD, hC2⟩⟩,
    fun ⟨hCa, ⟨hLCD, hC2⟩⟩ ↦ ⟨⟨hCa ▸ TauCeti.isCyclicCode_bot n, hC2⟩, hCa, hLCD⟩⟩

end H32Code

end Papers.arxiv_2502_18069
