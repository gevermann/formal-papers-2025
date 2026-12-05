module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.BasicDegrees
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# The Burnside Ring Cryptosystem (BRC) and Security Analysis for O(2)-BRC

This module formalizes Sections 3 and 4 (`main.tex:127-317`):
- General Burnside Ring Cryptosystem (BRC) encryption/decryption and involution round-trip
  correctness on any monoid or commutative monoid (`main.tex:129-168`);
- Shared secret key element $k_S = \prod_{j \in S} \deg_{\mathcal{V}_j} \in A(O(2))$, its
  involutory property $k_S^2 = (O(2))$, and round-trip encryption/decryption correctness;
- General basis-ordering encoding/decoding (`flow_chart.pdf`) and the natural dihedral
  encoding for $O(2)$-BRC (`o2protocol.pdf`, `[72, 73, 0, 32]`);
- Proposition `prop:support` (Support Preservation in $W_L$);
- Proposition `prop:indistinguishability` (Key Ambiguity on $W_L$) and Corollary
  `cor:infinite-nonid` (Infinite Non-Identifiability from Finite Data for $S \neq \emptyset$);
- CPA oracle response formulas (`eq:oracle`, `eq:Dx-coeff`, `def:counting_function`),
  Proposition `prop:CPA-distinguish` (CPA Distinguishability by Dihedral Probes), the
  deterministic one-query CPA distinguisher, and Remark `rem:O2-query` ($(O(2))$ probe).
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

/-! ### Section 3.1–3.2: General BRC protocol, secret key element, and round-trip correctness -/

/-- General BRC encryption $c = p \cdot k$ in a multiplicative structure (`main.tex:160`). -/
def brcEncrypt {R : Type*} [Mul R] (k p : R) : R := p * k

/-- General BRC decryption $p = c \cdot k$ in a multiplicative structure (`main.tex:164`). -/
def brcDecrypt {R : Type*} [Mul R] (k c : R) : R := c * k

/-- A finite commutative product of involutions is again an involution (`main.tex:142`). -/
theorem prod_involution_mul_self {R ι : Type*} [CommMonoid R] (S : Finset ι) (d : ι → R)
    (hd : ∀ j ∈ S, d j * d j = 1) :
    (∏ j ∈ S, d j) * (∏ j ∈ S, d j) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one hd

/-- General BRC round-trip correctness for any involutory key $k^2 = 1$ (`main.tex:164`). -/
theorem brcDecrypt_brcEncrypt_of_mul_self {R : Type*} [Monoid R] {k : R} (hk : k * k = 1)
    (p : R) :
    brcDecrypt k (brcEncrypt k p) = p := by
  rw [brcDecrypt, brcEncrypt, mul_assoc, hk, mul_one]

/-- General BRC round-trip correctness for a key formed as a product of commuting involutions
(`main.tex:142, 164`). -/
theorem brcDecrypt_brcEncrypt_prod_involution {R ι : Type*} [CommMonoid R] (S : Finset ι)
    (d : ι → R) (hd : ∀ j ∈ S, d j * d j = 1) (p : R) :
    brcDecrypt (∏ j ∈ S, d j) (brcEncrypt (∏ j ∈ S, d j) p) = p :=
  brcDecrypt_brcEncrypt_of_mul_self (prod_involution_mul_self S d hd) p

/-- The secret key element $k_S = \prod_{j \in S} \deg_{\mathcal{V}_j} \in A(O(2))$
associated to a finite set of positive representation indices $S \subset \mathbb{N}_+$
(`main.tex:142`). -/
noncomputable def keyElementO2 (S : Finset ℕ+) : BurnsideRingO2 :=
  ∏ j ∈ S, basicDegreeO2 (j : ℕ)

/-- The key element associated to the empty set is `(O(2))`. -/
@[simp]
theorem keyElementO2_empty : keyElementO2 ∅ = basisO2 :=
  one_burnsideRingO2_def

/-- The key element associated to a singleton `{s}` is `basicDegreeO2 s`. -/
@[simp]
theorem keyElementO2_singleton (s : ℕ+) : keyElementO2 {s} = basicDegreeO2 (s : ℕ) := by
  simp [keyElementO2]

/-- Every key element $k_S$ is an involution in $A(O(2))$: $k_S \cdot k_S = (O(2))$
(`main.tex:142`). -/
@[simp]
theorem keyElementO2_mul_self (S : Finset ℕ+) :
    keyElementO2 S * keyElementO2 S = basisO2 :=
  prod_involution_mul_self S (fun j ↦ basicDegreeO2 (j : ℕ))
    fun j _ ↦ basicDegreeO2_mul_self (j : ℕ)

/-- BRC encryption $c = p \cdot k$ in $A(O(2))$ (`main.tex:160`). -/
noncomputable def encrypt (k p : BurnsideRingO2) : BurnsideRingO2 :=
  p * k

/-- Definitional unfolding of `encrypt`. -/
theorem encrypt_def (k p : BurnsideRingO2) : encrypt k p = p * k := rfl

/-- BRC decryption $p = c \cdot k$ in $A(O(2))$ (`main.tex:164`). -/
noncomputable def decrypt (k c : BurnsideRingO2) : BurnsideRingO2 :=
  c * k

/-- Round-trip correctness of BRC encryption and decryption under `keyElementO2 S`
(`main.tex:164`). -/
@[simp]
theorem decrypt_encrypt (S : Finset ℕ+) (p : BurnsideRingO2) :
    decrypt (keyElementO2 S) (encrypt (keyElementO2 S) p) = p := by
  rw [decrypt, encrypt, mul_assoc, keyElementO2_mul_self, ← one_burnsideRingO2_def, mul_one]

/-- Ring encoding of a message vector $\vec{p} \in \mathbb{Z}^L$ under a secret basis ordering
$\mathcal{O} : \mathbb{N} \hookrightarrow \Phi_0^{\mathrm{closed}}(O(2))$ (`main.tex:158`). -/
noncomputable def ringEncode (ord : ℕ ↪ OrbitType O2)
    (hord : ∀ i : ℕ, ord i ∈ closedFiniteWeylOrbitTypes)
    {L : ℕ} (v : Fin L → ℤ) : BurnsideRingO2 :=
  ∑ i : Fin L, v i •
    ⟨BurnsideRing.basis (ord (i : ℕ)), fun _ ho ↦
      BurnsideRing.coeff_basis_of_ne fun h ↦ ho (h ▸ hord (i : ℕ))⟩

/-- Ring decoding of a plaintext element $p \in A(O(2))$ under a basis ordering $\mathcal{O}$
(`main.tex:166`). -/
noncomputable def ringDecode (ord : ℕ ↪ OrbitType O2) {L : ℕ} (p : BurnsideRingO2) : Fin L → ℤ :=
  fun i ↦ coeffO2 p (ord (i : ℕ))

/-- `ringDecode` left-inverts `ringEncode` for any injective basis ordering. -/
theorem ringDecode_ringEncode (ord : ℕ ↪ OrbitType O2)
    (hord : ∀ i : ℕ, ord i ∈ closedFiniteWeylOrbitTypes)
    {L : ℕ} (v : Fin L → ℤ) :
    ringDecode ord (ringEncode ord hord v) = v := by
  ext i
  rw [ringDecode, ringEncode, coeffO2_sum, Finset.sum_eq_single i]
  · rw [coeffO2_zsmul, coeffO2_def, BurnsideRing.coeff_basis_self, mul_one]
  · intro j _ hji
    have hne : ord (j : ℕ) ≠ ord (i : ℕ) := ord.injective.ne (Fin.val_ne_of_ne hji)
    rw [coeffO2_zsmul, coeffO2_def, BurnsideRing.coeff_basis_of_ne hne, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Full 6-step BRC protocol round-trip correctness (`main.tex:155-167`, `flow_chart.pdf`):
encoding a message vector $\vec{p} \in \mathbb{Z}^L$ under basis ordering $\mathcal{O}$,
encrypting with $k_S$, decrypting with $k_S$, and decoding recovers $\vec{p}$. -/
theorem ringDecode_decrypt_encrypt_ringEncode (ord : ℕ ↪ OrbitType O2)
    (hord : ∀ i : ℕ, ord i ∈ closedFiniteWeylOrbitTypes)
    (S : Finset ℕ+) {L : ℕ} (v : Fin L → ℤ) :
    ringDecode ord
      (decrypt (keyElementO2 S) (encrypt (keyElementO2 S) (ringEncode ord hord v))) = v := by
  rw [decrypt_encrypt, ringDecode_ringEncode]

/-- Secret basis ordering $\mathcal{O} : \mathbb{N} \hookrightarrow \Phi_0^{\mathrm{closed}}(O(2))$
determined by any equivalence `e : ℕ ≃ closedFiniteWeylOrbitTypes`. -/
def ordOfEquiv (e : ℕ ≃ closedFiniteWeylOrbitTypes) : ℕ ↪ OrbitType O2 :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

/-- Every image element `ordOfEquiv e i` lies in `closedFiniteWeylOrbitTypes`. -/
theorem ordOfEquiv_mem (e : ℕ ≃ closedFiniteWeylOrbitTypes) (i : ℕ) :
    ordOfEquiv e i ∈ closedFiniteWeylOrbitTypes :=
  (e i).2

/-! ### Section 3.3: Natural dihedral encoding, Figure 2 example, and Support Preservation -/

/-- Natural dihedral ring encoding $\vec{p} = (p_1, \dots, p_L) \mapsto \sum_{i=1}^L p_i (D_i)$
(`main.tex:175`). -/
noncomputable def naturalDihedralEncode {L : ℕ} (v : Fin L → ℤ) : BurnsideRingO2 :=
  ∑ i : Fin L, v i • basisDihedral ⟨(i : ℕ) + 1, Nat.succ_pos i⟩

/-- Natural dihedral ring decoding $p \mapsto (\mathrm{coeff}^{D_1}(p), \dots,
\mathrm{coeff}^{D_L}(p))$. -/
noncomputable def naturalDihedralDecode {L : ℕ} (p : BurnsideRingO2) : Fin L → ℤ :=
  fun i ↦ coeffO2 p (OrbitType.mk (dihedralSubgroupO2 ⟨(i : ℕ) + 1, Nat.succ_pos i⟩))

/-- `naturalDihedralDecode` left-inverts `naturalDihedralEncode`. -/
@[simp]
theorem naturalDihedralDecode_encode {L : ℕ} (v : Fin L → ℤ) :
    naturalDihedralDecode (naturalDihedralEncode v) = v := by
  ext i
  rw [naturalDihedralDecode, naturalDihedralEncode, coeffO2_sum, Finset.sum_eq_single i]
  · let pi : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos i⟩
    change v i * coeffO2 (basisDihedral pi) (OrbitType.mk (dihedralSubgroupO2 pi)) = v i
    rw [coeffO2_basisDihedral_dihedral]
    simp
  · intro j _ hji
    let pi : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos i⟩
    let pj : ℕ+ := ⟨(j : ℕ) + 1, Nat.succ_pos j⟩
    have hne : pj ≠ pi := fun h ↦
      hji (Fin.ext (by have := congrArg PNat.val h; dsimp [pi, pj] at this; omega))
    change v j * coeffO2 (basisDihedral pj) (OrbitType.mk (dihedralSubgroupO2 pi)) = 0
    rw [coeffO2_basisDihedral_dihedral]
    simp [hne]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Round-trip correctness of the natural dihedral BRC pipeline (`main.tex:175`). -/
theorem naturalDihedralDecode_decrypt_encrypt (S : Finset ℕ+) {L : ℕ} (v : Fin L → ℤ) :
    naturalDihedralDecode
      (decrypt (keyElementO2 S) (encrypt (keyElementO2 S) (naturalDihedralEncode v))) = v := by
  rw [decrypt_encrypt, naturalDihedralDecode_encode]

/-- Worked example from Figure 2 (`o2protocol.pdf`, `main.tex:177-182`):
the vector $(72, 73, 0, 32) \in \mathbb{Z}^4$ encodes to $72(D_1) + 73(D_2) + 32(D_4)$. -/
theorem o2_protocol_example :
    naturalDihedralEncode (![72, 73, 0, 32] : Fin 4 → ℤ) =
      (72 : ℤ) • basisDihedral 1 + (73 : ℤ) • basisDihedral 2 + (32 : ℤ) • basisDihedral 4 := by
  rw [naturalDihedralEncode, Fin.sum_univ_four]
  change (72 : ℤ) • basisDihedral 1 + (73 : ℤ) • basisDihedral 2 +
      (0 : ℤ) • basisDihedral 3 + (32 : ℤ) • basisDihedral 4 = _
  simp

/-- The finite-rank dihedral observation window
$W_L := \mathbb{Z}[\{(D_1), \dots, (D_L)\}] \subset A(O(2))$ (`main.tex:186, 207`). -/
noncomputable def dihedralWindow (L : ℕ) : Submodule ℤ BurnsideRingO2 :=
  Submodule.span ℤ {a : BurnsideRingO2 |
    ∃ k : ℕ+, (k : ℕ) ≤ L ∧ a = basisDihedral k}

/-- Every `basisDihedral k` with $k \le L$ belongs to `dihedralWindow L`. -/
theorem basisDihedral_mem_dihedralWindow {L : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ L) :
    basisDihedral k ∈ dihedralWindow L :=
  Submodule.subset_span ⟨k, hk, rfl⟩

/-- Every `naturalDihedralEncode v` for `v : Fin L → ℤ` belongs to `dihedralWindow L`. -/
theorem naturalDihedralEncode_mem_dihedralWindow {L : ℕ} (v : Fin L → ℤ) :
    naturalDihedralEncode v ∈ dihedralWindow L := by
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact basisDihedral_mem_dihedralWindow (show (i : ℕ) + 1 ≤ L from i.isLt)

/-- **Proposition `prop:support` (Support Preservation)** (`main.tex:185-195`):
for any plaintext $p \in W_L = \mathbb{Z}[\{(D_1), \dots, (D_L)\}]$ and any key $k_S$,
the ciphertext $c = p \cdot k_S$ lies in $W_L$. -/
theorem encrypt_mem_dihedralWindow {L : ℕ} {p : BurnsideRingO2} (hp : p ∈ dihedralWindow L)
    (S : Finset ℕ+) :
    encrypt (keyElementO2 S) p ∈ dihedralWindow L := by
  rw [encrypt]
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hiL, rfl⟩
    rw [keyElementO2, prod_basicDegreeO2_eq_sum_powerset, mul_add, basisDihedral_mul_basisO2,
      Finset.mul_sum]
    refine Submodule.add_mem _ (basisDihedral_mem_dihedralWindow hiL)
      (Submodule.sum_mem _ fun I _ ↦ ?_)
    rw [mul_smul_comm, basisDihedral_mul_basisDihedral, smul_smul]
    exact Submodule.smul_mem _ _ (basisDihedral_mem_dihedralWindow
      ((Nat.gcd_le_left _ i.pos).trans hiL))
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ihx

/-- **Proposition `prop:support`** (`main.tex:185-195`) for any finite product of basic degrees
$\deg_{\mathcal{V}_{k_j}}$ (including $k_j = 0$). -/
theorem mul_prod_basicDegreeO2_mem_dihedralWindow {L : ℕ} {p : BurnsideRingO2}
    (hp : p ∈ dihedralWindow L) {ι : Type*} (J : Finset ι) (k : ι → ℕ) :
    p * (∏ j ∈ J, basicDegreeO2 (k j)) ∈ dihedralWindow L := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hp
  | @insert a J ha ih =>
    rw [Finset.prod_insert ha, mul_comm (basicDegreeO2 (k a)), ← mul_assoc]
    cases hk : k a with
    | zero => simpa [basicDegreeO2_zero, ← one_burnsideRingO2_def] using ih
    | succ n =>
      let s : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have h := encrypt_mem_dihedralWindow ih {s}
      rwa [encrypt_def, keyElementO2_singleton] at h

/-- The encryption linear endomorphism $T_{k_S}|_{W_L} : W_L \to_{\mathbb{Z}} W_L$
(`prop:support`, `main.tex:185-195`). -/
noncomputable def encryptWindowEnd (L : ℕ) (S : Finset ℕ+) :
    dihedralWindow L →ₗ[ℤ] dihedralWindow L where
  toFun p := ⟨encrypt (keyElementO2 S) p.1, encrypt_mem_dihedralWindow p.2 S⟩
  map_add' p q := Subtype.ext (add_mul p.1 q.1 (keyElementO2 S))
  map_smul' c p := Subtype.ext (smul_mul_assoc c p.1 (keyElementO2 S))

/-! ### Section 4.1–4.2: Key Ambiguity on $W_L$ and Infinite Non-Identifiability -/

/-- Prime-scaled key set $S' = \{s \cdot q \mid s \in S\}$ (`main.tex:217`). -/
def scaleKeySet (q : ℕ+) (S : Finset ℕ+) : Finset ℕ+ :=
  S.image (fun s ↦ s * q)

/-- Scaling the empty key set produces `∅`. -/
@[simp]
theorem scaleKeySet_empty (q : ℕ+) : scaleKeySet q ∅ = ∅ := rfl

private lemma finsetGcd_scaleKeySet (q : ℕ+) (I : Finset ℕ+) :
    finsetGcd (scaleKeySet q I) = (q : ℕ) * finsetGcd I := by
  induction I using Finset.induction_on with
  | empty => simp [scaleKeySet]
  | @insert a I ha ih =>
    have himg : scaleKeySet q (insert a I) = insert (a * q) (scaleKeySet q I) :=
      Finset.image_insert _ _ _
    rw [himg, finsetGcd_insert, finsetGcd_insert, ih, PNat.mul_coe, mul_comm (a : ℕ) (q : ℕ),
      Nat.gcd_mul_left]

private lemma gcd_mul_eq_gcd_of_prime_gt {i q : ℕ+} {L : ℕ} (hi : (i : ℕ) ≤ L)
    (hq_prime : Nat.Prime (q : ℕ)) (hq_gt : L < (q : ℕ)) (g : ℕ) :
    Nat.gcd (i : ℕ) ((q : ℕ) * g) = Nat.gcd (i : ℕ) g := by
  have hi_lt_q : (i : ℕ) < (q : ℕ) := lt_of_le_of_lt hi hq_gt
  have hndvd : ¬ ((q : ℕ) ∣ (i : ℕ)) := Nat.not_dvd_of_pos_of_lt i.pos hi_lt_q
  have hcop : Nat.Coprime (q : ℕ) (i : ℕ) :=
    (hq_prime.coprime_iff_not_dvd).mpr hndvd
  exact Nat.Coprime.gcd_mul_left_cancel_right g hcop

private lemma basisDihedral_mul_keyElementO2_scaleKeySet {L : ℕ} {i q : ℕ+}
    (hi : (i : ℕ) ≤ L) (hq_prime : Nat.Prime (q : ℕ)) (hq_gt : L < (q : ℕ))
    (S : Finset ℕ+) :
    basisDihedral i * keyElementO2 (scaleKeySet q S) =
      basisDihedral i * keyElementO2 S := by
  have hinj_mul : Function.Injective (fun s : ℕ+ ↦ s * q) := fun _ _ h ↦ mul_right_cancel h
  have hinj_pow : Set.InjOn (scaleKeySet q) (S.powerset.erase ∅ : Set (Finset ℕ+)) :=
    fun _ _ _ _ h ↦ Finset.image_injective hinj_mul h
  have hpow_img : (scaleKeySet q S).powerset.erase ∅ =
      (S.powerset.erase ∅).image (scaleKeySet q) := by
    ext J
    simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hne, hsub⟩
      rw [scaleKeySet, Finset.subset_image_iff] at hsub
      rcases hsub with ⟨I, hIS, rfl⟩
      exact ⟨I, ⟨fun h ↦ hne (by simp [h]), hIS⟩, rfl⟩
    · rintro ⟨I, ⟨hne, hIS⟩, rfl⟩
      exact ⟨fun h ↦ hne (Finset.image_eq_empty.mp h), Finset.image_subset_image hIS⟩
  rw [keyElementO2, keyElementO2, prod_basicDegreeO2_eq_sum_powerset,
    prod_basicDegreeO2_eq_sum_powerset, mul_add, mul_add, hpow_img, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_image hinj_pow]
  congr 1
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
  have hI'_ne : (scaleKeySet q I).Nonempty := hI_ne.image _
  have hcard : (scaleKeySet q I).card = I.card := Finset.card_image_of_injOn hinj_mul.injOn
  have hgcd_eq : pnatGcd i (pnatFinsetGcd (scaleKeySet q I)) = pnatGcd i (pnatFinsetGcd I) := by
    apply PNat.coe_injective
    rw [pnatGcd_coe, pnatGcd_coe, pnatFinsetGcd_coe_of_nonempty hI'_ne,
      pnatFinsetGcd_coe_of_nonempty hI_ne, finsetGcd_scaleKeySet]
    exact gcd_mul_eq_gcd_of_prime_gt hi hq_prime hq_gt (finsetGcd I)
  rw [mul_smul_comm, basisDihedral_mul_basisDihedral, mul_smul_comm,
    basisDihedral_mul_basisDihedral, hcard, hgcd_eq]

/-- **Proposition `prop:indistinguishability` (Key Ambiguity on $W_L$)** (`main.tex:215-226`):
for any key index set $S$ and any prime $q > L$, the scaled key $S' = \{s \cdot q \mid s \in S\}$
induces the exact same encryption operator on $W_L$ as $S$. -/
theorem encrypt_eq_on_dihedralWindow_of_prime_gt {L : ℕ} (S : Finset ℕ+) {q : ℕ+}
    (hq_prime : Nat.Prime (q : ℕ)) (hq_gt : L < (q : ℕ))
    {p : BurnsideRingO2} (hp : p ∈ dihedralWindow L) :
    encrypt (keyElementO2 (scaleKeySet q S)) p = encrypt (keyElementO2 S) p := by
  rw [encrypt, encrypt]
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hiL, rfl⟩
    exact basisDihedral_mul_keyElementO2_scaleKeySet hiL hq_prime hq_gt S
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul, add_mul, ihx, ihy]
  | smul r x _ ihx => rw [smul_mul_assoc, smul_mul_assoc, ihx]

/-- **Proposition `prop:indistinguishability` (Key Ambiguity on $W_L$)** as an equality of linear
endomorphisms `encryptWindowEnd L (scaleKeySet q S) = encryptWindowEnd L S` (`main.tex:215-226`). -/
theorem encryptWindowEnd_eq_of_prime_gt {L : ℕ} (S : Finset ℕ+) {q : ℕ+}
    (hq_prime : Nat.Prime (q : ℕ)) (hq_gt : L < (q : ℕ)) :
    encryptWindowEnd L (scaleKeySet q S) = encryptWindowEnd L S :=
  LinearMap.ext fun p ↦ Subtype.ext (encrypt_eq_on_dihedralWindow_of_prime_gt S hq_prime hq_gt p.2)

/-- Recursive sequence of strictly increasing primes strictly greater than `L`. -/
noncomputable def primeSeqAbove (L : ℕ) : ℕ → ℕ+
  | 0 =>
    let p := Nat.find (Nat.exists_infinite_primes (L + 1))
    ⟨p, (Nat.find_spec (Nat.exists_infinite_primes (L + 1))).2.pos⟩
  | n + 1 =>
    let bound := max (L + 1) ((primeSeqAbove L n : ℕ) + 1)
    let p := Nat.find (Nat.exists_infinite_primes bound)
    ⟨p, (Nat.find_spec (Nat.exists_infinite_primes bound)).2.pos⟩

private lemma primeSeqAbove_spec (L n : ℕ) :
    Nat.Prime (primeSeqAbove L n : ℕ) ∧ L < (primeSeqAbove L n : ℕ) := by
  cases n with
  | zero =>
    have h := Nat.find_spec (Nat.exists_infinite_primes (L + 1))
    dsimp [primeSeqAbove]
    exact ⟨h.2, by omega⟩
  | succ n =>
    have h := Nat.find_spec
      (Nat.exists_infinite_primes (max (L + 1) ((primeSeqAbove L n : ℕ) + 1)))
    dsimp [primeSeqAbove]
    exact ⟨h.2, by omega⟩

private lemma primeSeqAbove_strictMono (L : ℕ) : StrictMono (primeSeqAbove L) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h := Nat.find_spec
    (Nat.exists_infinite_primes (max (L + 1) ((primeSeqAbove L n : ℕ) + 1)))
  change (primeSeqAbove L n : ℕ) <
    Nat.find (Nat.exists_infinite_primes (max (L + 1) ((primeSeqAbove L n : ℕ) + 1)))
  omega

private noncomputable def emptyKeyElem (c L n : ℕ) (hc : 0 < c) : ℕ+ :=
  ⟨c * Nat.factorial L * (primeSeqAbove L n : ℕ),
    Nat.mul_pos (Nat.mul_pos hc (Nat.factorial_pos L)) (primeSeqAbove L n).pos⟩

private noncomputable def emptyKeyEquivWitness (L n : ℕ) : Finset ℕ+ :=
  {emptyKeyElem 2 L n (by decide), emptyKeyElem 3 L n (by decide)}

private lemma emptyKeyEquivWitness_injective (L : ℕ) :
    Function.Injective (emptyKeyEquivWitness L) := by
  intro m n heq
  have hsup : ∀ k : ℕ, (emptyKeyEquivWitness L k).sup (fun x : ℕ+ ↦ (x : ℕ)) =
      3 * Nat.factorial L * (primeSeqAbove L k : ℕ) := by
    intro k
    rw [emptyKeyEquivWitness, Finset.sup_insert, Finset.sup_singleton]
    change max (2 * Nat.factorial L * (primeSeqAbove L k : ℕ))
      (3 * Nat.factorial L * (primeSeqAbove L k : ℕ)) = _
    exact max_eq_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hmax := congrArg (fun T : Finset ℕ+ ↦ T.sup (fun x : ℕ+ ↦ (x : ℕ))) heq
  rw [hsup, hsup] at hmax
  have hpos : 0 < 3 * Nat.factorial L := Nat.mul_pos (by decide) (Nat.factorial_pos L)
  exact (primeSeqAbove_strictMono L).injective
    (PNat.coe_injective (Nat.eq_of_mul_eq_mul_left hpos hmax))

private lemma encrypt_emptyKeyEquivWitness_eq {L : ℕ} (n : ℕ) {p : BurnsideRingO2}
    (hp : p ∈ dihedralWindow L) :
    encrypt (keyElementO2 (emptyKeyEquivWitness L n)) p = encrypt (keyElementO2 ∅) p := by
  rw [encrypt, encrypt]
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hiL, rfl⟩
    let a : ℕ+ := emptyKeyElem 2 L n (by decide)
    let b : ℕ+ := emptyKeyElem 3 L n (by decide)
    have hab : a ≠ b := fun h ↦ by
      have hval := congrArg PNat.val h
      have hpos : 0 < Nat.factorial L * (primeSeqAbove L n : ℕ) :=
        Nat.mul_pos (Nat.factorial_pos L) (primeSeqAbove L n).pos
      change 2 * Nat.factorial L * (primeSeqAbove L n : ℕ) =
        3 * Nat.factorial L * (primeSeqAbove L n : ℕ) at hval
      nlinarith
    have hiF : (i : ℕ) ∣ Nat.factorial L := Nat.dvd_factorial i.pos hiL
    have hia : (i : ℕ) ∣ (a : ℕ) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hiF 2) _
    have hib : (i : ℕ) ∣ (b : ℕ) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hiF 3) _
    have hig : (i : ℕ) ∣ (pnatGcd a b : ℕ) := Nat.dvd_gcd hia hib
    have hmul_eq : ∀ y : ℕ+, (i : ℕ) ∣ (y : ℕ) →
        basisDihedral i * basisDihedral y = (2 : ℤ) • basisDihedral i := fun y hy ↦ by
      rw [basisDihedral_mul_basisDihedral, show pnatGcd i y = i from
        PNat.coe_injective (Nat.gcd_eq_left hy)]
    have hkey : emptyKeyEquivWitness L n = {a, b} := rfl
    rw [hkey, keyElementO2, Finset.prod_pair hab, basicDegreeO2_pnat_mul, keyElementO2_empty,
      basisDihedral_mul_basisO2, mul_add, mul_sub, mul_sub, basisDihedral_mul_basisO2,
      mul_smul_comm, hmul_eq a hia, hmul_eq b hib, hmul_eq (pnatGcd a b) hig]
    module
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul, add_mul, ihx, ihy]
  | smul r x _ ihx => rw [smul_mul_assoc, smul_mul_assoc, ihx]

/-- **Corollary `cor:infinite-nonid` (Infinite Non-Identifiability from Finite Data)**
(`main.tex:228-235`): for any finite observation window $W_L$ and any key index set $S$,
there exist infinitely many distinct key sets $S'$ generating the exact same encryption
transformation on $W_L$. -/
theorem exists_infinite_indistinguishable_keys (L : ℕ) (S : Finset ℕ+) :
    {S' : Finset ℕ+ | ∀ p ∈ dihedralWindow L,
      encrypt (keyElementO2 S') p = encrypt (keyElementO2 S) p}.Infinite := by
  by_cases hS : S.Nonempty
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ scaleKeySet (primeSeqAbove L n) S) ?_ fun n p hp ↦ ?_
    · intro m n heq
      rcases hS with ⟨s₀, hs₀⟩
      have hmax := congrArg (fun T : Finset ℕ+ ↦ T.sup (fun x : ℕ+ ↦ (x : ℕ))) heq
      have hsup : ∀ q : ℕ+, (scaleKeySet q S).sup (fun x : ℕ+ ↦ (x : ℕ)) =
          (S.sup (fun x : ℕ+ ↦ (x : ℕ))) * (q : ℕ) := fun q ↦ le_antisymm
        (Finset.sup_le fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          exact Nat.mul_le_mul_right _ (Finset.le_sup hs))
        ((Nat.le_div_iff_mul_le q.pos).mp (Finset.sup_le fun s hs ↦
          (Nat.le_div_iff_mul_le q.pos).mpr (by
            have hmem : s * q ∈ scaleKeySet q S := Finset.mem_image_of_mem _ hs
            have hle := Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) hmem
            rwa [PNat.mul_coe] at hle)))
      rw [hsup, hsup] at hmax
      have hsup_pos : 0 < S.sup (fun x : ℕ+ ↦ (x : ℕ)) :=
        lt_of_lt_of_le s₀.pos (Finset.le_sup hs₀)
      exact (primeSeqAbove_strictMono L).injective
        (PNat.coe_injective (Nat.eq_of_mul_eq_mul_left hsup_pos hmax))
    · obtain ⟨hq_prime, hq_gt⟩ := primeSeqAbove_spec L n
      exact encrypt_eq_on_dihedralWindow_of_prime_gt S hq_prime hq_gt hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact Set.infinite_of_injective_forall_mem (emptyKeyEquivWitness_injective L)
      fun n _ hp ↦ encrypt_emptyKeyEquivWitness_eq n hp

/-- Finite observation consistency in **Corollary `cor:infinite-nonid`** (`main.tex:228-235`):
for any finite set of plaintext-ciphertext observations `obs` confined to $W_L$ under any key $S$,
infinitely many distinct key sets $S'$ agree with all observations in `obs`. -/
theorem exists_infinite_keys_consistent_with_observations (L : ℕ)
    (obs : Finset (BurnsideRingO2 × BurnsideRingO2)) {S : Finset ℕ+}
    (hobs : ∀ pc ∈ obs, pc.1 ∈ dihedralWindow L ∧ pc.2 = encrypt (keyElementO2 S) pc.1) :
    {S' : Finset ℕ+ | ∀ pc ∈ obs, pc.2 = encrypt (keyElementO2 S') pc.1}.Infinite := by
  refine (exists_infinite_indistinguishable_keys L S).mono fun S' hS' pc hpc ↦ ?_
  obtain ⟨hp_mem, hpc_eq⟩ := hobs pc hpc
  exact hpc_eq.trans (hS' pc.1 hp_mem).symm

/-! ### Section 4.3: Chosen-Plaintext Attack (CPA) Vulnerability -/

/-- Dihedral coefficient function $\alpha_S(n) := \mathrm{coeff}^{D_n}(k_S)$
(`eq:key-coeff`, `main.tex:245-256`). -/
noncomputable def alphaKey (S : Finset ℕ+) (n : ℕ+) : ℤ :=
  coeffO2 (keyElementO2 S) (OrbitType.mk (dihedralSubgroupO2 n))

/-- **Equation `eq:key-coeff`** (`main.tex:249-256`): closed-form formula for the dihedral
coefficient $\alpha_S(s_0) = \mathrm{coeff}^{D_{s_0}}(k_S)$. -/
theorem alphaKey_eq (S : Finset ℕ+) (s₀ : ℕ+) :
    alphaKey S s₀ =
      -(if s₀ ∈ S then (1 : ℤ) else 0) +
        2 * ∑ I ∈ (S.powerset.erase ∅).erase {s₀},
          (-2 : ℤ) ^ (I.card - 2) * (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0) :=
  coeffO2_prod_basicDegreeO2 S s₀

/-- The `(O(2))` coefficient of every key element `keyElementO2 S` is `1`. -/
@[simp]
theorem coeffO2_keyElementO2_top (S : Finset ℕ+) :
    coeffO2 (keyElementO2 S) (OrbitType.mk ⊤) = 1 := by
  rw [keyElementO2, prod_basicDegreeO2_eq_sum_powerset]
  simp only [coeffO2_add, coeffO2_basisO2_top, coeffO2_sum, coeffO2_zsmul,
    coeffO2_basisDihedral_top, mul_zero, Finset.sum_const_zero, add_zero]

/-- The `(SO(2))` coefficient of every key element `keyElementO2 S` is `0`. -/
@[simp]
theorem coeffO2_keyElementO2_SO2 (S : Finset ℕ+) :
    coeffO2 (keyElementO2 S) (OrbitType.mk SO2) = 0 := by
  rw [keyElementO2, prod_basicDegreeO2_eq_sum_powerset]
  simp only [coeffO2_add, coeffO2_basisO2_SO2, coeffO2_sum, coeffO2_zsmul,
    coeffO2_basisDihedral_SO2, mul_zero, Finset.sum_const_zero, add_zero]

/-- Canonical expansion $k_S = (O(2)) + \sum_{n \ge 1} \alpha_S(n)(D_n)$ (`main.tex:245`). -/
theorem keyElementO2_eq_basisO2_add_sum_alphaKey (S : Finset ℕ+) :
    keyElementO2 S =
      basisO2 + ∑ n ∈ dihedralSupport (keyElementO2 S), alphaKey S n • basisDihedral n := by
  conv_lhs => rw [eq_sum_basisO2 (keyElementO2 S)]
  simp [alphaKey]

/-- **Equation `eq:oracle`** (`main.tex:260-264`):
$(D_x) \cdot k_S = (D_x) + \sum_{n \ge 1} 2 \alpha_S(n) (D_{\gcd(x, n)})$. -/
theorem basisDihedral_mul_keyElementO2 (S : Finset ℕ+) (x : ℕ+) :
    basisDihedral x * keyElementO2 S =
      basisDihedral x +
        ∑ n ∈ dihedralSupport (keyElementO2 S),
          (2 * alphaKey S n) • basisDihedral (pnatGcd x n) := by
  conv_lhs => rw [keyElementO2_eq_basisO2_add_sum_alphaKey S]
  rw [mul_add, basisDihedral_mul_basisO2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_smul_comm, basisDihedral_mul_basisDihedral, smul_smul]
  simp [mul_comm]

/-- The arithmetic divisor-sum function
$\beta_S(x) := \sum_{n \ge 1,\, x \mid n} \alpha_S(n)$
(`def:counting_function`, `main.tex:272-275`). -/
noncomputable def betaKey (S : Finset ℕ+) (x : ℕ+) : ℤ :=
  ∑ n ∈ (dihedralSupport (keyElementO2 S)).filter (fun n : ℕ+ ↦ (x : ℕ) ∣ (n : ℕ)), alphaKey S n

/-- Infinite-domain divisor-sum characterization of `betaKey` (`def:counting_function`,
`main.tex:272-275`). -/
theorem betaKey_eq_finsum (S : Finset ℕ+) (x : ℕ+) :
    betaKey S x = ∑ᶠ n : ℕ+, if (x : ℕ) ∣ (n : ℕ) then alphaKey S n else 0 := by
  classical
  have hsupp : Function.support (fun n : ℕ+ ↦ if (x : ℕ) ∣ (n : ℕ) then alphaKey S n else 0) ⊆
      (dihedralSupport (keyElementO2 S) : Set ℕ+) := by
    intro n hn
    by_contra hnot
    rw [Finset.mem_coe, mem_dihedralSupport_iff, not_not] at hnot
    exact hn (by change (if (x : ℕ) ∣ (n : ℕ) then alphaKey S n else 0) = 0; simp [alphaKey, hnot])
  rw [betaKey, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_filter]

/-- **Equation `eq:Dx-coeff`** (`main.tex:267-276`):
$\mathrm{coeff}^{D_x}\!\big((D_x) \cdot k_S\big) = 1 + 2\,\beta_S(x)$. -/
theorem coeffO2_basisDihedral_mul_keyElementO2 (S : Finset ℕ+) (x : ℕ+) :
    coeffO2 (basisDihedral x * keyElementO2 S) (OrbitType.mk (dihedralSubgroupO2 x)) =
      1 + 2 * betaKey S x := by
  rw [basisDihedral_mul_keyElementO2, betaKey]
  simp only [coeffO2_add, coeffO2_basisDihedral_dihedral, ↓reduceIte, coeffO2_sum, coeffO2_zsmul,
    mul_ite, mul_one, mul_zero]
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hiff : pnatGcd x n = x ↔ (x : ℕ) ∣ (n : ℕ) :=
    ⟨fun h ↦ (pnatGcd_coe x n ▸ congrArg PNat.val h) ▸ Nat.gcd_dvd_right (x : ℕ) (n : ℕ),
      fun h ↦ PNat.coe_injective (by rw [pnatGcd_coe]; exact Nat.gcd_eq_left h)⟩
  by_cases hdvd : (x : ℕ) ∣ (n : ℕ)
  · simp [hiff.mpr hdvd, hdvd]
  · have hne : pnatGcd x n ≠ x := fun h ↦ hdvd (hiff.mp h)
    simp [hne, hdvd]

/-- Parity characterization of $\alpha_S(s_0)$ (`main.tex:298`):
$\alpha_S(s_0)$ is even iff $s_0 \notin S$ (equivalently, odd iff $s_0 \in S$). -/
theorem even_alphaKey_iff_notMem (S : Finset ℕ+) (s₀ : ℕ+) :
    Even (alphaKey S s₀) ↔ s₀ ∉ S := by
  rw [alphaKey, keyElementO2, coeffO2_prod_basicDegreeO2]
  have heven_tail : Even (2 * ∑ I ∈ (S.powerset.erase ∅).erase {s₀},
      (-2 : ℤ) ^ (I.card - 2) * (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0)) :=
    even_two_mul _
  rw [Int.even_add]
  by_cases hs₀ : s₀ ∈ S <;> simp [hs₀]

/-- Nonemptiness of the symmetric difference $S_0 \triangle S_1$ whenever $S_0 \neq S_1$. -/
theorem symmDiff_nonempty_of_ne {S₀ S₁ : Finset ℕ+} (hne : S₀ ≠ S₁) :
    (symmDiff S₀ S₁).Nonempty := by
  classical
  rw [Finset.nonempty_iff_ne_empty]
  exact fun h ↦ hne (symmDiff_eq_bot.mp h)

private lemma betaKey_max_symmDiff_ne {S₀ S₁ : Finset ℕ+} (hne : S₀ ≠ S₁) :
    let xStar : ℕ+ := (symmDiff S₀ S₁).max' (symmDiff_nonempty_of_ne hne)
    betaKey S₀ xStar ≠ betaKey S₁ xStar := by
  classical
  intro xStar
  have hxStar_mem : xStar ∈ symmDiff S₀ S₁ := Finset.max'_mem _ (symmDiff_nonempty_of_ne hne)
  have hxStar_max : ∀ n ∈ symmDiff S₀ S₁, (n : ℕ) ≤ (xStar : ℕ) :=
    fun n hn ↦ Finset.le_max' _ n hn
  have hparity_xStar : ¬ Even (alphaKey S₀ xStar - alphaKey S₁ xStar) := by
    rw [Int.even_sub, even_alphaKey_iff_notMem, even_alphaKey_iff_notMem, Finset.mem_symmDiff] at *
    rcases hxStar_mem with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [h0, h1]
  let U : Finset ℕ+ :=
    insert xStar (dihedralSupport (keyElementO2 S₀) ∪ dihedralSupport (keyElementO2 S₁))
  have hbeta_eq : ∀ S : Finset ℕ+, dihedralSupport (keyElementO2 S) ⊆ U →
      betaKey S xStar = alphaKey S xStar +
        ∑ n ∈ U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ) ∧ xStar ≠ n), alphaKey S n := by
    intro S hsub
    rw [betaKey, Finset.sum_filter, Finset.sum_subset hsub fun n _ hn ↦ by
      rw [mem_dihedralSupport_iff, not_not] at hn; change alphaKey S n = 0 at hn; simp [hn],
      ← Finset.sum_filter]
    have hxU : xStar ∈ U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, dvd_refl _⟩
    have hsplit : (U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ))).erase xStar =
        U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ) ∧ xStar ≠ n) := by
      ext n; simp only [Finset.mem_erase, ne_eq, Finset.mem_filter]; tauto
    rw [← Finset.add_sum_erase _ _ hxU, hsplit]
  have hdiff : betaKey S₀ xStar - betaKey S₁ xStar =
      (alphaKey S₀ xStar - alphaKey S₁ xStar) +
        ∑ n ∈ U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ) ∧ xStar ≠ n),
          (alphaKey S₀ n - alphaKey S₁ n) := by
    rw [hbeta_eq S₀ (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
      hbeta_eq S₁ (Finset.subset_union_right.trans (Finset.subset_insert _ _)),
      Finset.sum_sub_distrib]
    ring
  have heven_tail : Even (∑ n ∈ U.filter (fun n : ℕ+ ↦ (xStar : ℕ) ∣ (n : ℕ) ∧ xStar ≠ n),
      (alphaKey S₀ n - alphaKey S₁ n)) := by
    refine Finset.even_sum (f := fun n : ℕ+ ↦ alphaKey S₀ n - alphaKey S₁ n) fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨_, hdvd, hne_nx⟩
    have hle : (xStar : ℕ) ≤ (n : ℕ) := Nat.le_of_dvd n.pos hdvd
    have hgt : (xStar : ℕ) < (n : ℕ) :=
      lt_of_le_of_ne hle (fun h ↦ hne_nx (PNat.coe_injective h))
    have hn_not_symm : n ∉ symmDiff S₀ S₁ := fun hmem ↦ by
      have := hxStar_max n hmem; omega
    rw [Int.even_sub, even_alphaKey_iff_notMem, even_alphaKey_iff_notMem]
    rw [Finset.mem_symmDiff] at hn_not_symm
    tauto
  intro heq
  have heven0 : Even (betaKey S₀ xStar - betaKey S₁ xStar) := by rw [heq, sub_self]; exact Even.zero
  rw [hdiff, Int.even_add] at heven0
  exact hparity_xStar (heven0.mpr heven_tail)

/-- **Proposition `prop:CPA-distinguish` (CPA Distinguishability by Dihedral Probes)**
(`main.tex:288-306`): for any two distinct key sets $S_0 \neq S_1$, there exists
$x \in \mathbb{N}_+$ such that $\beta_{S_0}(x) \neq \beta_{S_1}(x)$ and
$(D_x) \cdot k_{S_0} \neq (D_x) \cdot k_{S_1}$. -/
theorem cpa_distinguish_dihedral_probe {S₀ S₁ : Finset ℕ+} (hne : S₀ ≠ S₁) :
    ∃ x : ℕ+,
      betaKey S₀ x ≠ betaKey S₁ x ∧
        basisDihedral x * keyElementO2 S₀ ≠ basisDihedral x * keyElementO2 S₁ := by
  let xStar : ℕ+ := (symmDiff S₀ S₁).max' (symmDiff_nonempty_of_ne hne)
  have hbeta_ne : betaKey S₀ xStar ≠ betaKey S₁ xStar := betaKey_max_symmDiff_ne hne
  refine ⟨xStar, hbeta_ne, fun hprod ↦ hbeta_ne ?_⟩
  have hcoeff := congrArg (fun a ↦ coeffO2 a (OrbitType.mk (dihedralSubgroupO2 xStar))) hprod
  rw [coeffO2_basisDihedral_mul_keyElementO2, coeffO2_basisDihedral_mul_keyElementO2] at hcoeff
  omega

/-- Equivalence in **Proposition `prop:CPA-distinguish`** (`main.tex:291-294`):
$\exists x,\, (D_x) \cdot k_{S_0} \neq (D_x) \cdot k_{S_1}$ if and only if
$\exists x,\, \beta_{S_0}(x) \neq \beta_{S_1}(x)$. -/
theorem cpa_distinguish_iff_betaKey (S₀ S₁ : Finset ℕ+) :
    (∃ x : ℕ+, basisDihedral x * keyElementO2 S₀ ≠ basisDihedral x * keyElementO2 S₁) ↔
      (∃ x : ℕ+, betaKey S₀ x ≠ betaKey S₁ x) := by
  constructor
  · rintro ⟨_, hx⟩
    have hne : S₀ ≠ S₁ := by rintro rfl; exact hx rfl
    obtain ⟨xStar, hbeta, _⟩ := cpa_distinguish_dihedral_probe hne
    exact ⟨xStar, hbeta⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun hprod ↦ hx ?_⟩
    have hcoeff := congrArg (fun a ↦ coeffO2 a (OrbitType.mk (dihedralSubgroupO2 x))) hprod
    rw [coeffO2_basisDihedral_mul_keyElementO2, coeffO2_basisDihedral_mul_keyElementO2] at hcoeff
    omega

/-- Deterministic one-query CPA distinguisher using any witness probe $x \in \mathbb{N}_+$
with $\beta_{S_0}(x) \neq \beta_{S_1}(x)$ (`main.tex:308-309`). -/
noncomputable def cpaDistinguisherOfWitness (S₁ : Finset ℕ+) (x : ℕ+)
    (c : BurnsideRingO2) : Bool := by
  classical
  exact decide (coeffO2 c (OrbitType.mk (dihedralSubgroupO2 x)) = 1 + 2 * betaKey S₁ x)

/-- Correctness of `cpaDistinguisherOfWitness` for any witness $x \in \mathbb{N}_+$ with
$\beta_{S_0}(x) \neq \beta_{S_1}(x)$ (`main.tex:308-309`). -/
theorem cpaDistinguisherOfWitness_spec {S₀ S₁ : Finset ℕ+} {x : ℕ+}
    (hx : betaKey S₀ x ≠ betaKey S₁ x) (b : Bool) :
    cpaDistinguisherOfWitness S₁ x
      (encrypt (keyElementO2 (if b then S₁ else S₀)) (basisDihedral x)) = b := by
  classical
  dsimp only [cpaDistinguisherOfWitness]
  rw [encrypt, coeffO2_basisDihedral_mul_keyElementO2]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    exact fun hcoeff ↦ hx (by omega)
  · simp

/-- Deterministic one-query CPA distinguisher (`main.tex:308-309`): given distinct candidate
keys $S_0 \neq S_1$ and a single oracle ciphertext $c = (D_{x^*}) \cdot k_{S_b}$, recovers
$b \in \{\mathrm{false}, \mathrm{true}\}$ with certainty. -/
noncomputable def cpaDistinguisher (S₀ S₁ : Finset ℕ+) (hne : S₀ ≠ S₁)
    (c : BurnsideRingO2) : Bool :=
  cpaDistinguisherOfWitness S₁ ((symmDiff S₀ S₁).max' (symmDiff_nonempty_of_ne hne)) c

/-- Correctness of the one-query CPA distinguisher `cpaDistinguisher` (`main.tex:308-309`). -/
theorem cpaDistinguisher_spec {S₀ S₁ : Finset ℕ+} (hne : S₀ ≠ S₁) (b : Bool) :
    let xStar : ℕ+ := (symmDiff S₀ S₁).max' (symmDiff_nonempty_of_ne hne)
    cpaDistinguisher S₀ S₁ hne
      (encrypt (keyElementO2 (if b then S₁ else S₀)) (basisDihedral xStar)) = b :=
  cpaDistinguisherOfWitness_spec (betaKey_max_symmDiff_ne hne) b

/-- **Remark `rem:O2-query` (Trivial distinguisher via $(O(2))$)** (`main.tex:311-314`):
querying $p = (O(2))$ returns $c = k_S$ directly, and $k_{S_0} \neq k_{S_1}$ whenever
$S_0 \neq S_1$. -/
theorem encrypt_basisO2_eq_keyElementO2 (S : Finset ℕ+) :
    encrypt (keyElementO2 S) basisO2 = keyElementO2 S :=
  one_mul (keyElementO2 S)

theorem keyElementO2_injective : Function.Injective keyElementO2 := by
  intro S₀ S₁ heq
  by_contra hne
  obtain ⟨x, _, hprod⟩ := cpa_distinguish_dihedral_probe hne
  exact hprod (by rw [heq])

/-- The infinite-rank dihedral submodule
$\langle (D_n) : n \in \mathbb{N}_+ \rangle_{\mathbb{Z}} \subset A(O(2))$
(`rem:O2-query`, `main.tex:313`). -/
noncomputable def dihedralSpan : Submodule ℤ BurnsideRingO2 :=
  Submodule.span ℤ (Set.range basisDihedral)

/-- Every dihedral basis element `(D_x)` belongs to `dihedralSpan`. -/
theorem basisDihedral_mem_dihedralSpan (x : ℕ+) : basisDihedral x ∈ dihedralSpan :=
  Submodule.subset_span ⟨x, rfl⟩

private lemma dihedralWindow_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    dihedralWindow L₁ ≤ dihedralWindow L₂ :=
  Submodule.span_mono fun _ ⟨k, hk, heq⟩ ↦ ⟨k, hk.trans h, heq⟩

/-- Every finite subset of `dihedralSpan` is contained in `dihedralWindow L` for some `L : ℕ`. -/
theorem exists_dihedralWindow_of_finset_subset_dihedralSpan (P : Finset BurnsideRingO2)
    (hP : ∀ p ∈ P, p ∈ dihedralSpan) :
    ∃ L : ℕ, ∀ p ∈ P, p ∈ dihedralWindow L := by
  classical
  have hsingle : ∀ p ∈ dihedralSpan, ∃ L : ℕ, p ∈ dihedralWindow L := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨k, rfl⟩; exact ⟨k, basisDihedral_mem_dihedralWindow le_rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨L₁, hx⟩; rcases hy with ⟨L₂, hy⟩
      exact ⟨max L₁ L₂, Submodule.add_mem _ (dihedralWindow_mono (le_max_left _ _) hx)
        (dihedralWindow_mono (le_max_right _ _) hy)⟩
    | smul r x _ hx => rcases hx with ⟨L, hx⟩; exact ⟨L, Submodule.smul_mem _ _ hx⟩
  induction P using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a P _ ih =>
    obtain ⟨L₁, haL⟩ := hsingle a (hP a (Finset.mem_insert_self _ _))
    obtain ⟨L₂, hPL⟩ := ih fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    refine ⟨max L₁ L₂, fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · exact dihedralWindow_mono (le_max_left _ _) haL
    · exact dihedralWindow_mono (le_max_right _ _) (hPL p hpP)

/-- Even when admissible CPA queries are restricted to `dihedralSpan`, any finite set of
plaintext-ciphertext observations under any key `S` is matched by infinitely many keys `S'`. -/
theorem exists_infinite_keys_consistent_with_dihedralSpan_observations
    (obs : Finset (BurnsideRingO2 × BurnsideRingO2)) {S : Finset ℕ+}
    (hobs : ∀ pc ∈ obs, pc.1 ∈ dihedralSpan ∧ pc.2 = encrypt (keyElementO2 S) pc.1) :
    {S' : Finset ℕ+ | ∀ pc ∈ obs, pc.2 = encrypt (keyElementO2 S') pc.1}.Infinite := by
  classical
  obtain ⟨L, hL⟩ := exists_dihedralWindow_of_finset_subset_dihedralSpan (obs.image Prod.fst)
    fun p hp ↦ by rcases Finset.mem_image.mp hp with ⟨pc, hpc, rfl⟩; exact (hobs pc hpc).1
  exact exists_infinite_keys_consistent_with_observations L obs fun pc hpc ↦
    ⟨hL pc.1 (Finset.mem_image_of_mem _ hpc), (hobs pc hpc).2⟩

/-- Even when admissible CPA queries are restricted to `dihedralSpan`, any two distinct
key sets `S₀ ≠ S₁` are distinguished by a single query `p ∈ dihedralSpan`
(`rem:O2-query`, `main.tex:311-314`). -/
theorem cpa_distinguish_in_dihedralSpan {S₀ S₁ : Finset ℕ+} (hne : S₀ ≠ S₁) :
    ∃ p ∈ dihedralSpan, encrypt (keyElementO2 S₀) p ≠ encrypt (keyElementO2 S₁) p := by
  obtain ⟨x, _, hprod⟩ := cpa_distinguish_dihedral_probe hne
  exact ⟨basisDihedral x, basisDihedral_mem_dihedralSpan x, hprod⟩

end Papers.arxiv_2510_10901
