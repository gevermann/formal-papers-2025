module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.DiagonalHierarchy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Properties, Pictures, and Appendix C Lemmas for Diagonal Gates in $\mathcal{CH}$

This module derives the structural consequences of the Cui–Gottesman–Krishna theorem
(`Papers.arxiv_2507_14370.DiagonalHierarchy`):
- Group structure of $\mathcal{D}_k^n$ and $\mathcal{D}^n$ (`Lemma \ref{diagGroup}`, L710),
- Inclusions $\mathcal{D}_k^n \subseteq Diag_k^n \subseteq \mathcal{D}_{k+n}^n$ (L869),
  `Lemma \ref{D3/D2}` (L222), `Lemma \ref{diag}` (L706), and `Lemma \ref{gsc}` (L695),
- All five diagonal lemmas of Appendix C (L828, L833, L840, L846, L871),
- Multi-controlled phase gates $\Lambda^m(Z^{1/2^l})$ (exact level $l + m + 1$ and L863 witness),
  $Z$-rotation picture Eq. (L824), and cardinality formula Eq. (L866),
- Level-3 monomial gate necessary conditions (`monomial_mem_cliffordHierarchy_three`).
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Subgroup Structure, Inclusions, and Cardinality -/

/-- **Lemma `diagGroup` (main.tex:710)** at level $k \ge 1$: $\mathcal{D}_k^n$ is a subgroup of
`QubitUnitary n`. -/
noncomputable def diagHierarchyGroup (n k : ℕ) (hk : 1 ≤ k) : Subgroup (QubitUnitary n) where
  carrier := diagHierarchySet n k
  one_mem' := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk 1).mpr
    ⟨0, isDiagHierarchyCoeff_zero n k, (diagRootUnitary_zero n k).symm⟩
  mul_mem' := by
    intro D₁ D₂ h₁ h₂
    rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D₁).mp h₁ with ⟨f₁, hf₁, rfl⟩
    rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D₂).mp h₂ with ⟨f₂, hf₂, rfl⟩
    exact (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk _).mpr
      ⟨f₁ + f₂, hf₁.add hf₂, (diagRootUnitary_add f₁ f₂).symm⟩
  inv_mem' := by
    intro D hD
    rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D).mp hD with ⟨f, hf, rfl⟩
    exact (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk _).mpr
      ⟨-f, hf.neg, (diagRootUnitary_neg f).symm⟩

/-- Every diagonal gate in $\mathcal{CH}_k$ ($k \ge 1$) equals a global phase times an element of
$\mathcal{D}_k^n$. -/
theorem exists_phase_mem_diagHierarchySet {n k : ℕ} (hk : 1 ≤ k) {D : QubitUnitary n}
    (hD : IsDiagonal D) (hCH : D ∈ cliffordHierarchy n k) :
    ∃ (c : ℂ) (hc : star c * c = 1), phaseUnitary n c hc * D ∈ diagHierarchySet n k := by
  let c : ℂ := (diagEntry D 0)⁻¹
  have hc : star c * c = 1 := by
    have h1 := hD.star_mul_diagEntry 0
    simp only [c, star_inv₀, ← mul_inv, h1, inv_one]
  refine ⟨c, hc, (mem_diagHierarchySet_iff _).mpr ⟨(phaseUnitary_isDiagonal _ _).mul hD, ?_, ?_⟩⟩
  · rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD, diagEntry_phaseUnitary]
    exact inv_mul_cancel₀ (hD.diagEntry_ne_zero 0)
  · by_cases h2 : 2 ≤ k
    · exact (phaseUnitary_mul_mem_cliffordHierarchy_iff h2 _ _ _).mpr hCH
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [mem_cliffordHierarchy_one_iff] at hCH ⊢
      rcases (mem_pauliGroup_iff D).mp hCH with ⟨r, a, b, hEq⟩
      have ha0 : a = 0 := by
        by_contra hane
        have hz : D.1 0 a = 0 := by
          rw [hD.val_eq_diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hane)]
        rw [hEq, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
          Cslib.Quantum.pauliString_apply, zero_add] at hz
        simp only [↓reduceIte] at hz
        have h1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        have h2' : (signVal (b ⬝ᵥ a) : ℂ) ≠ 0 := by cases b ⬝ᵥ a <;> simp [signVal]
        exact mul_ne_zero h1 h2' hz
      subst ha0
      have h00 : diagEntry D 0 = Complex.I ^ r.val := by
        rw [hEq, pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul,
          (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal b),
          diagEntry_pauliPhaseUnitary, diagEntry_pauliZUnitary]
        have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
          simp only [dotProduct]
          apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
        simp [hdot, signVal]
      have hph : phaseUnitary n c hc = pauliPhaseUnitary n (-r) := by
        apply Subtype.ext
        have hc_eq : c = Complex.I ^ (-r).val := by
          simp only [c, h00, ← zmodRoot_two_apply, ← zmodRoot_neg]
        simp [phaseUnitary_val, pauliPhaseUnitary_val, hc_eq]
      rw [hph]
      exact (pauliGroup n).mul_mem (pauliPhaseUnitary_mem_pauliGroup n (-r)) hCH

/-- **Lemma `diagGroup` (main.tex:710)**: All diagonal gates in $\mathcal{CH}$ form a subgroup of
`QubitUnitary n`. -/
noncomputable def diagCliffordHierarchyGroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := { D | IsDiagonal D ∧ inCliffordHierarchy n D }
  one_mem' := ⟨isDiagonal_one n, one_inCliffordHierarchy n⟩
  mul_mem' := by
    rintro D₁ D₂ ⟨hD₁, hCH₁'⟩ ⟨hD₂, hCH₂'⟩
    rcases (inCliffordHierarchy_iff D₁).mp hCH₁' with ⟨k₁, hk₁, hCH₁⟩
    rcases (inCliffordHierarchy_iff D₂).mp hCH₂' with ⟨k₂, hk₂, hCH₂⟩
    let k := max 2 (max k₁ k₂)
    have hk2 : 2 ≤ k := le_max_left _ _
    have h1' : D₁ ∈ cliffordHierarchy n k :=
      cliffordHierarchy_mono (le_trans (le_max_left k₁ k₂) (le_max_right 2 _)) hCH₁
    have h2' : D₂ ∈ cliffordHierarchy n k :=
      cliffordHierarchy_mono (le_trans (le_max_right k₁ k₂) (le_max_right 2 _)) hCH₂
    rcases exists_phase_mem_diagHierarchySet (by omega : 1 ≤ k) hD₁ h1' with ⟨c₁, hc₁, hmem₁⟩
    rcases exists_phase_mem_diagHierarchySet (by omega : 1 ≤ k) hD₂ h2' with ⟨c₂, hc₂, hmem₂⟩
    have hprod : (phaseUnitary n c₁ hc₁ * D₁) * (phaseUnitary n c₂ hc₂ * D₂) ∈
        diagHierarchySet n k :=
      (diagHierarchyGroup n k (by omega)).mul_mem hmem₁ hmem₂
    have hc12 : star (c₁ * c₂) * (c₁ * c₂) = 1 := by
      rw [star_mul']
      calc star c₁ * star c₂ * (c₁ * c₂) = (star c₁ * c₁) * (star c₂ * c₂) := by ring
        _ = 1 := by rw [hc₁, hc₂, mul_one]
    have heq : (phaseUnitary n c₁ hc₁ * D₁) * (phaseUnitary n c₂ hc₂ * D₂) =
        phaseUnitary n (c₁ * c₂) hc12 * (D₁ * D₂) := by
      rw [← phaseUnitary_mul c₁ c₂ hc₁ hc₂]
      calc (phaseUnitary n c₁ hc₁ * D₁) * (phaseUnitary n c₂ hc₂ * D₂)
          = phaseUnitary n c₁ hc₁ * (D₁ * phaseUnitary n c₂ hc₂) * D₂ := by group
        _ = phaseUnitary n c₁ hc₁ * (phaseUnitary n c₂ hc₂ * D₁) * D₂ := by
              rw [← phaseUnitary_mul_comm c₂ hc₂ D₁]
        _ = (phaseUnitary n c₁ hc₁ * phaseUnitary n c₂ hc₂) * (D₁ * D₂) := by group
    rw [heq, mem_diagHierarchySet_iff] at hprod
    refine ⟨hD₁.mul hD₂, (inCliffordHierarchy_iff _).mpr ⟨k, by omega, ?_⟩⟩
    exact (phaseUnitary_mul_mem_cliffordHierarchy_iff hk2 _ _ _).mp hprod.2.2
  inv_mem' := by
    rintro D ⟨hD, hCH'⟩
    rcases (inCliffordHierarchy_iff D).mp hCH' with ⟨k, hk, hCH⟩
    refine ⟨hD.inv, (inCliffordHierarchy_iff _).mpr ⟨k, hk, ?_⟩⟩
    rw [← conjUnitary_diag hD]
    exact (conjUnitary_mem_cliffordHierarchy_iff D).mpr hCH

/-- Membership characterization for `diagCliffordHierarchyGroup n`. -/
theorem mem_diagCliffordHierarchyGroup_iff {n : ℕ} (D : QubitUnitary n) :
    D ∈ diagCliffordHierarchyGroup n ↔ IsDiagonal D ∧ inCliffordHierarchy n D :=
  Iff.rfl

/-- Inclusion $\mathcal{D}_k^n \subseteq Diag_k^n$ (main.tex:869). -/
theorem diagHierarchySet_subset_diagRootGroup (n k : ℕ) (hk : 1 ≤ k) :
    diagHierarchySet n k ⊆ (diagRootGroup n k : Set (QubitUnitary n)) := by
  intro D hD
  rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D).mp hD with ⟨f, hf, rfl⟩
  exact (mem_diagRootGroup_iff _).mpr ⟨f, ((isDiagHierarchyCoeff_iff k f).mp hf).1, rfl⟩

/-- Iterated `doubleLift` embedding `ZMod (2 ^ k) →+ ZMod (2 ^ (k + r))`. -/
def iterDoubleLift (k : ℕ) : (r : ℕ) → ZMod (2 ^ k) →+ ZMod (2 ^ (k + r))
  | 0 => AddMonoidHom.id _
  | r + 1 => (doubleLift (k + r)).comp (iterDoubleLift k r)

theorem zmodRoot_iterDoubleLift (k r : ℕ) (a : ZMod (2 ^ k)) :
    zmodRoot (k + r) (iterDoubleLift k r a) = zmodRoot k a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change zmodRoot (k + r + 1) (doubleLift (k + r) (iterDoubleLift k r a)) = zmodRoot k a
    rw [zmodRoot_doubleLift, ih]

theorem two_pow_dvd_iterDoubleLift (k r : ℕ) (a : ZMod (2 ^ k)) :
    ((2 : ZMod (2 ^ (k + r))) ^ r) ∣ iterDoubleLift k r a := by
  induction r with
  | zero => simp
  | succ r ih =>
    change ((2 : ZMod (2 ^ (k + r + 1))) ^ (r + 1)) ∣ doubleLift (k + r) (iterDoubleLift k r a)
    exact (two_pow_succ_dvd_doubleLift_iff (k + r) r _).mpr ih

/-- Sharp inclusion $Diag_k^n \subseteq \mathcal{D}_{k + n - 1}^n$ (and hence
$\mathcal{D}_{k + n}^n$, main.tex:869). -/
theorem diagRootGroup_subset_diagHierarchySet_sharp (n k : ℕ) (hk : 1 ≤ k) :
    (diagRootGroup n k : Set (QubitUnitary n)) ⊆ diagHierarchySet n (k + (n - 1)) := by
  intro D hD
  rcases (mem_diagRootGroup_iff D).mp hD with ⟨f, hf0, rfl⟩
  let f' : (Fin n → Bool) → ZMod (2 ^ (k + (n - 1))) := fun x => iterDoubleLift k (n - 1) (f x)
  rw [mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega)]
  refine ⟨f', (isDiagHierarchyCoeff_iff _ f').mpr ⟨by simp [f', hf0], fun S hS => ?_⟩, ?_⟩
  · have hle : S.card - 1 ≤ n - 1 := by
      have hcard : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      omega
    have hmc : mobiusCoeff f' S = iterDoubleLift k (n - 1) (mobiusCoeff f S) :=
      mobiusCoeff_map (iterDoubleLift k (n - 1)) f S
    rw [hmc]
    exact dvd_trans (pow_dvd_pow 2 hle) (two_pow_dvd_iterDoubleLift k (n - 1) _)
  · apply IsDiagonal.ext (diagRootUnitary_isDiagonal f) (diagRootUnitary_isDiagonal f')
    intro x
    simp [f', zmodRoot_iterDoubleLift]

/-- Inclusion $Diag_k^n \subseteq \mathcal{D}_{k + n}^n$ (main.tex:869). -/
theorem diagRootGroup_subset_diagHierarchySet (n k : ℕ) (hk : 1 ≤ k) :
    (diagRootGroup n k : Set (QubitUnitary n)) ⊆ diagHierarchySet n (k + n) := by
  intro D hD
  have h1 := (mem_diagHierarchySet_iff D).mp (diagRootGroup_subset_diagHierarchySet_sharp n k hk hD)
  exact (mem_diagHierarchySet_iff D).mpr ⟨h1.1, h1.2.1, cliffordHierarchy_mono (by omega) h1.2.2⟩

/-- A diagonal unitary lies in $\mathcal{CH}$ iff up to global phase it belongs to
`diagRootGroup n k` for some $k \ge 1$. -/
theorem isDiagonal_inCliffordHierarchy_iff_exists_diagRoot {n : ℕ} {D : QubitUnitary n}
    (hD : IsDiagonal D) :
    inCliffordHierarchy n D ↔
      ∃ (c : ℂ) (hc : star c * c = 1) (k : ℕ), 1 ≤ k ∧
        phaseUnitary n c hc * D ∈ diagRootGroup n k := by
  rw [inCliffordHierarchy_iff]
  constructor
  · rintro ⟨k, hk, hCH⟩
    rcases exists_phase_mem_diagHierarchySet hk hD hCH with ⟨c, hc, hmem⟩
    exact ⟨c, hc, k, hk, diagHierarchySet_subset_diagRootGroup n k hk hmem⟩
  · rintro ⟨c, hc, k, hk, hmem⟩
    have hCH := ((mem_diagHierarchySet_iff _).mp
      (diagRootGroup_subset_diagHierarchySet n k hk hmem)).2.2
    have hk2 : 2 ≤ max 2 (k + n) := le_max_left _ _
    have hCH' : phaseUnitary n c hc * D ∈ cliffordHierarchy n (max 2 (k + n)) :=
      cliffordHierarchy_mono (le_max_right _ _) hCH
    exact ⟨max 2 (k + n), by omega,
      (phaseUnitary_mul_mem_cliffordHierarchy_iff hk2 _ _ _).mp hCH'⟩

/-- **Lemma `D3/D2` (main.tex:222)**: Every gate in $Diag_3^n \setminus Diag_2^n$ lies in
$\mathcal{D}_k^n \setminus \mathcal{D}_2^n$ for some $k \ge 3$. -/
theorem diagRoot3_not_diagRoot2_mem_diagHierarchy {n : ℕ} {D : QubitUnitary n}
    (h3 : D ∈ diagRootGroup n 3) (h2 : D ∉ diagRootGroup n 2) :
    ∃ k : ℕ, 3 ≤ k ∧ D ∈ diagHierarchySet n k ∧ D ∉ diagHierarchySet n 2 := by
  refine ⟨3 + n, by omega, diagRootGroup_subset_diagHierarchySet n 3 (by omega) h3, ?_⟩
  intro hmem2
  exact h2 (diagHierarchySet_subset_diagRootGroup n 2 (by omega) hmem2)

/-- Conjugation by any permutation preserves `diagRootGroup n k` up to a global phase
(main.tex:869: conjugation preserves the spectrum). -/
theorem diagRootGroup_conj_perm_phase {n k : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hD : D ∈ diagRootGroup n k) :
    ∃ (c : ℂ) (hc : star c * c = 1),
      phaseUnitary n c hc * (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) ∈
        diagRootGroup n k := by
  rcases (mem_diagRootGroup_iff_entries D).mp hD with ⟨hdiag, _, hpow⟩
  have hconj : IsDiagonal (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) :=
    hdiag.conj_perm σ
  let c : ℂ := (diagEntry D (σ⁻¹ 0))⁻¹
  have hc : star c * c = 1 := by
    have h1 := hdiag.star_mul_diagEntry (σ⁻¹ 0)
    simp only [c, star_inv₀, ← mul_inv, h1, inv_one]
  refine ⟨c, hc, (mem_diagRootGroup_iff_entries _).mpr
    ⟨(phaseUnitary_isDiagonal _ _).mul hconj, ?_, ?_⟩⟩
  · rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hconj, diagEntry_phaseUnitary,
      diagEntry_conj_perm]
    exact inv_mul_cancel₀ (hdiag.diagEntry_ne_zero _)
  · intro x
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hconj, diagEntry_phaseUnitary,
      diagEntry_conj_perm, mul_pow, inv_pow, hpow (σ⁻¹ 0), hpow (σ⁻¹ x), inv_one, one_mul]

/-- **Lemma `diag` (main.tex:706)**: Conjugating a diagonal gate in $\mathcal{CH}$ by any
permutation gate keeps it in $\mathcal{CH}$. -/
theorem diag_conj_perm_inCliffordHierarchy {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hD : IsDiagonal D) (hCH : inCliffordHierarchy n D) :
    inCliffordHierarchy n (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) := by
  rcases (isDiagonal_inCliffordHierarchy_iff_exists_diagRoot hD).mp hCH with ⟨c, hc, k, hk, hmem⟩
  rcases diagRootGroup_conj_perm_phase σ hmem with ⟨c', hc', hmem'⟩
  have hc'c : star (c' * c) * (c' * c) = 1 := by
    rw [star_mul']
    calc star c' * star c * (c' * c) = (star c' * c') * (star c * c) := by ring
      _ = 1 := by rw [hc', hc, mul_one]
  have heq : phaseUnitary n c' hc' *
      (permUnitaryHom n σ * (phaseUnitary n c hc * D) * (permUnitaryHom n σ)⁻¹) =
      phaseUnitary n (c' * c) hc'c *
        (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) := by
    rw [← phaseUnitary_mul c' c hc' hc]
    calc phaseUnitary n c' hc' *
          (permUnitaryHom n σ * (phaseUnitary n c hc * D) * (permUnitaryHom n σ)⁻¹)
        = phaseUnitary n c' hc' *
          ((permUnitaryHom n σ * phaseUnitary n c hc) * D * (permUnitaryHom n σ)⁻¹) := by group
      _ = phaseUnitary n c' hc' *
          ((phaseUnitary n c hc * permUnitaryHom n σ) * D * (permUnitaryHom n σ)⁻¹) := by
            rw [← phaseUnitary_mul_comm c hc (permUnitaryHom n σ)]
      _ = (phaseUnitary n c' hc' * phaseUnitary n c hc) *
          (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) := by group
  rw [heq] at hmem'
  exact (isDiagonal_inCliffordHierarchy_iff_exists_diagRoot (hD.conj_perm σ)).mpr
    ⟨c' * c, hc'c, k, hk, hmem'⟩

/-- **Lemma `gsc` (main.tex:695)**: If a permutation gate $P$ and a diagonal gate $D$ both lie in
$\mathcal{CH}$, then $P D \in \mathcal{CH}$. -/
theorem perm_mul_diag_inCliffordHierarchy {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hP : inCliffordHierarchy n (permUnitaryHom n σ))
    (hD : IsDiagonal D) (hDCH : inCliffordHierarchy n D) :
    inCliffordHierarchy n (permUnitaryHom n σ * D) := by
  rcases (inCliffordHierarchy_iff _).mp hP with ⟨k, hk, hPCH⟩
  suffices h : ∀ k, 1 ≤ k → ∀ (σ : Equiv.Perm (Fin n → Bool)) (D : QubitUnitary n),
      permUnitaryHom n σ ∈ cliffordHierarchy n k →
      IsDiagonal D → inCliffordHierarchy n D →
      inCliffordHierarchy n (permUnitaryHom n σ * D) from h k hk σ D hPCH hD hDCH
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ σ D hPCH hD hDCH
    cases k with
    | zero =>
      have hC : permUnitaryHom n σ ∈ cliffordGroup n :=
        pauliGroup_le_cliffordGroup n ((mem_cliffordHierarchy_one_iff _).mp hPCH)
      simpa using (mul_clifford_inCliffordHierarchy_iff hC (cliffordGroup n).one_mem D).mpr hDCH
    | succ k' =>
      rw [inCliffordHierarchy_iff_forall_conj]
      intro Q hQ
      rcases (mem_pauliGroup_iff Q).mp hQ with ⟨r, a, b, rfl⟩
      have hcomm_phase : (permUnitaryHom n σ * D) *
          (pauliPhaseUnitary n r * pauliStringUnitary a b) * (permUnitaryHom n σ * D)⁻¹ =
          pauliPhaseUnitary n r *
            ((permUnitaryHom n σ * D) * pauliStringUnitary a b * (permUnitaryHom n σ * D)⁻¹) := by
        calc (permUnitaryHom n σ * D) * (pauliPhaseUnitary n r * pauliStringUnitary a b) *
              (permUnitaryHom n σ * D)⁻¹
            = ((permUnitaryHom n σ * D) * pauliPhaseUnitary n r) * pauliStringUnitary a b *
              (permUnitaryHom n σ * D)⁻¹ := by group
          _ = (pauliPhaseUnitary n r * (permUnitaryHom n σ * D)) * pauliStringUnitary a b *
              (permUnitaryHom n σ * D)⁻¹ := by rw [pauliPhaseUnitary_mul_comm]
          _ = _ := by group
      rw [hcomm_phase]
      have hphC : pauliPhaseUnitary n r ∈ cliffordGroup n :=
        pauliGroup_le_cliffordGroup n (pauliPhaseUnitary_mem_pauliGroup n r)
      rw [← mul_one (pauliPhaseUnitary n r * _),
        mul_clifford_inCliffordHierarchy_iff hphC (cliffordGroup n).one_mem]
      -- Split `(P D) (X^a Z^b) (P D)⁻¹` into `(P X^a P⁻¹) * P (X^a D X^a D⁻¹ Z^b) P⁻¹`
      let τ : Equiv.Perm (Fin n → Bool) := σ * Equiv.addRight a * σ⁻¹
      have hPτ : permUnitaryHom n τ =
          permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ := by
        simp [τ, pauliXUnitary_eq_permUnitaryHom]
      have hPτ_mem : permUnitaryHom n τ ∈ cliffordHierarchy n (k' + 1) := by
        rw [hPτ]
        exact (mem_cliffordHierarchy_succ_iff (by omega) _).mp hPCH
          (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a)
      let D₁ : QubitUnitary n := pauliXUnitary a * D * pauliXUnitary a * D⁻¹ * pauliZUnitary b
      have hD₁_diag : IsDiagonal D₁ := by
        have hXDX : IsDiagonal (pauliXUnitary a * D * (pauliXUnitary a)⁻¹) := by
          rw [pauliXUnitary_eq_permUnitaryHom]; exact hD.conj_perm _
        have hXDX' : pauliXUnitary a * D * pauliXUnitary a =
            pauliXUnitary a * D * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
        simpa [D₁, hXDX'] using (hXDX.mul hD.inv).mul (pauliZUnitary_isDiagonal b)
      have hD₁_CH : inCliffordHierarchy n D₁ := by
        have hXDX_CH : inCliffordHierarchy n (pauliXUnitary a * D * (pauliXUnitary a)⁻¹) := by
          rw [pauliXUnitary_eq_permUnitaryHom]
          exact diag_conj_perm_inCliffordHierarchy _ hD hDCH
        have hXDX' : pauliXUnitary a * D * pauliXUnitary a =
            pauliXUnitary a * D * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
        have h1 : pauliXUnitary a * D * pauliXUnitary a ∈ diagCliffordHierarchyGroup n := by
          rw [hXDX']
          exact ⟨by rw [pauliXUnitary_eq_permUnitaryHom]; exact hD.conj_perm _, hXDX_CH⟩
        have h2 : D⁻¹ ∈ diagCliffordHierarchyGroup n :=
          (diagCliffordHierarchyGroup n).inv_mem ⟨hD, hDCH⟩
        have h3 : pauliZUnitary b ∈ diagCliffordHierarchyGroup n :=
          ⟨pauliZUnitary_isDiagonal b, (inCliffordHierarchy_iff _).mpr ⟨1, le_rfl,
            (mem_cliffordHierarchy_one_iff _).mpr (pauliZUnitary_mem_pauliGroup b)⟩⟩
        exact ((diagCliffordHierarchyGroup n).mul_mem
          ((diagCliffordHierarchyGroup n).mul_mem h1 h2) h3).2
      let D₂ : QubitUnitary n := permUnitaryHom n σ * D₁ * (permUnitaryHom n σ)⁻¹
      have hD₂_diag : IsDiagonal D₂ := hD₁_diag.conj_perm σ
      have hD₂_CH : inCliffordHierarchy n D₂ :=
        diag_conj_perm_inCliffordHierarchy σ hD₁_diag hD₁_CH
      have hfactor : (permUnitaryHom n σ * D) * pauliStringUnitary a b *
          (permUnitaryHom n σ * D)⁻¹ = permUnitaryHom n τ * D₂ := by
        have hcommZ : D * pauliZUnitary b = pauliZUnitary b * D :=
          hD.mul_comm (pauliZUnitary_isDiagonal b)
        have hcommX : (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) * pauliZUnitary b =
            pauliZUnitary b * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) := by
          have hdiag' : IsDiagonal (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) := by
            have h1 : pauliXUnitary a * D * pauliXUnitary a =
                pauliXUnitary a * D * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
            rw [h1, pauliXUnitary_eq_permUnitaryHom]
            exact (hD.conj_perm _).mul hD.inv
          exact hdiag'.mul_comm (pauliZUnitary_isDiagonal b)
        -- Actually check: `(P D) (X^a Z^b) (P D)⁻¹ = P (D X^a D⁻¹ Z^b) P⁻¹`
        -- `= (P X^a P⁻¹) * P (X^a D X^a D⁻¹ Z^b) P⁻¹`!
        rw [pauliStringUnitary_eq_mul, hPτ]
        simp only [D₂, D₁]
        have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
        have hinner : D * (pauliXUnitary a * pauliZUnitary b) * D⁻¹ =
            pauliXUnitary a * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹ * pauliZUnitary b) := by
          calc D * (pauliXUnitary a * pauliZUnitary b) * D⁻¹
              = (D * pauliXUnitary a) * (pauliZUnitary b * D⁻¹) := by group
            _ = (D * pauliXUnitary a) * (D⁻¹ * pauliZUnitary b) := by
                  rw [hD.inv.mul_comm (pauliZUnitary_isDiagonal b)]
            _ = (pauliXUnitary a * pauliXUnitary a) * D * pauliXUnitary a * D⁻¹ *
                  pauliZUnitary b := by rw [hX2, one_mul]; group
            _ = _ := by group
        have hmid : (permUnitaryHom n σ * D) * (pauliXUnitary a * pauliZUnitary b) *
            (permUnitaryHom n σ * D)⁻¹ =
            permUnitaryHom n σ * (D * (pauliXUnitary a * pauliZUnitary b) * D⁻¹) *
              (permUnitaryHom n σ)⁻¹ := by group
        rw [hmid, hinner]
        group
      rw [hfactor]
      exact ih (by omega) τ D₂ hPτ_mem hD₂_diag hD₂_CH

/-! ### Appendix C Lemmas (main.tex:828–875) -/

/-- **Appendix C Lemma (main.tex:871)**: For any $d \in Diag_{k+1}^n$, $d^2 \in Diag_k^n$. -/
theorem diagRootGroup_sq_mem {n k : ℕ} {D : QubitUnitary n} (hD : D ∈ diagRootGroup n (k + 1)) :
    D ^ 2 ∈ diagRootGroup n k := by
  rcases (mem_diagRootGroup_iff_entries D).mp hD with ⟨hdiag, h0, hpow⟩
  have hsq : D ^ 2 = D * D := sq D
  rw [hsq, mem_diagRootGroup_iff_entries]
  refine ⟨hdiag.mul hdiag, ?_, ?_⟩
  · rw [hdiag.diagEntry_mul hdiag, h0, mul_one]
  · intro x
    rw [hdiag.diagEntry_mul hdiag, ← sq, ← pow_mul, ← pow_succ']
    exact hpow x

/-- **Appendix C Lemma (main.tex:828)**: For any $d \in \mathcal{D}_{k+1}^n$ ($k \ge 1$),
$d^2 \in \mathcal{D}_k^n$. -/
theorem diagHierarchySet_sq_mem {n k : ℕ} (hk : 1 ≤ k) {D : QubitUnitary n}
    (hD : D ∈ diagHierarchySet n (k + 1)) :
    D ^ 2 ∈ diagHierarchySet n k := by
  rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff (by omega) D).mp hD with ⟨f, hf, rfl⟩
  have hf' := (isDiagHierarchyCoeff_iff (k + 1) f).mp hf
  let castH : ZMod (2 ^ (k + 1)) →+ ZMod (2 ^ k) :=
    (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))).toAddMonoidHom
  let g : (Fin n → Bool) → ZMod (2 ^ k) := fun x => castH (f x)
  rw [mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk]
  refine ⟨g, (isDiagHierarchyCoeff_iff k g).mpr ⟨by simp [g, hf'.1], fun S hS => ?_⟩, ?_⟩
  · rw [show mobiusCoeff g S = castH (mobiusCoeff f S) from mobiusCoeff_map castH f S]
    rcases hf'.2 S hS with ⟨c, hc⟩
    refine ⟨castH c, ?_⟩
    change (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))) (mobiusCoeff f S) = _
    rw [hc, map_mul, map_pow, map_ofNat]
    rfl
  · have hD2 : IsDiagonal ((diagRootUnitary f) ^ 2) := by
      rw [sq]; exact (diagRootUnitary_isDiagonal f).mul (diagRootUnitary_isDiagonal f)
    apply IsDiagonal.ext hD2 (diagRootUnitary_isDiagonal g)
    intro x
    rw [sq, (diagRootUnitary_isDiagonal f).diagEntry_mul (diagRootUnitary_isDiagonal f),
      diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, ← sq, zmodRoot_succ_sq]
    rfl

/-- **Appendix C Lemma (main.tex:833)**: For diagonal gates $d' \notin \mathcal{CH}$ and
$d \in \mathcal{CH}$, $d' d \notin \mathcal{CH}$. -/
theorem not_inCliffordHierarchy_mul_diag {n : ℕ} {D' D : QubitUnitary n}
    (hD' : IsDiagonal D') (hD : IsDiagonal D)
    (hnot : ¬ inCliffordHierarchy n D') (hmem : inCliffordHierarchy n D) :
    ¬ inCliffordHierarchy n (D' * D) := by
  intro hprod
  have h1 : D' * D ∈ diagCliffordHierarchyGroup n := ⟨hD'.mul hD, hprod⟩
  have h2 : D⁻¹ ∈ diagCliffordHierarchyGroup n :=
    (diagCliffordHierarchyGroup n).inv_mem ⟨hD, hmem⟩
  have h3 : (D' * D) * D⁻¹ ∈ diagCliffordHierarchyGroup n :=
    (diagCliffordHierarchyGroup n).mul_mem h1 h2
  rw [mul_inv_cancel_right] at h3
  exact hnot h3.2

/-- **Appendix C Lemma (main.tex:840)**: For any diagonal $d \notin \mathcal{CH}$ and any
permutation $\pi$, $\pi d \pi^{-1} \notin \mathcal{CH}$. -/
theorem not_inCliffordHierarchy_conj_perm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hD : IsDiagonal D) (hnot : ¬ inCliffordHierarchy n D) :
    ¬ inCliffordHierarchy n (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) := by
  intro hmem
  have hback := diag_conj_perm_inCliffordHierarchy σ⁻¹ (hD.conj_perm σ) hmem
  have heq : permUnitaryHom n σ⁻¹ * (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) *
      (permUnitaryHom n σ⁻¹)⁻¹ = D := by
    rw [map_inv]; group
  rw [heq] at hback
  exact hnot hback

/-- **Appendix C Lemma (main.tex:846)**: For any diagonal $d \notin \mathcal{CH}$,
$d^2 \notin \mathcal{CH}$. -/
theorem not_inCliffordHierarchy_diag_sq {n : ℕ} {D : QubitUnitary n}
    (hD : IsDiagonal D) (hnot : ¬ inCliffordHierarchy n D) :
    ¬ inCliffordHierarchy n (D ^ 2) := by
  intro hsq
  have hD2 : IsDiagonal (D ^ 2) := by rw [sq]; exact hD.mul hD
  rcases (isDiagonal_inCliffordHierarchy_iff_exists_diagRoot hD2).mp hsq with
    ⟨c, hc, k, hk, hmem2⟩
  rcases (mem_diagRootGroup_iff_entries _).mp hmem2 with ⟨_, h0, hpow⟩
  -- Pull out `D(0)⁻¹` as phase and show `(D(0)⁻¹ * D(x))^(2^(k+1)) = 1`
  let c0 : ℂ := (diagEntry D 0)⁻¹
  have hc0 : star c0 * c0 = 1 := by
    have h1 := hD.star_mul_diagEntry 0
    simp only [c0, star_inv₀, ← mul_inv, h1, inv_one]
  have hc_eq : c = (diagEntry D 0 ^ 2)⁻¹ := by
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD2, diagEntry_phaseUnitary,
      sq, hD.diagEntry_mul hD, ← sq] at h0
    exact eq_inv_of_mul_eq_one_left h0
  have hmem : phaseUnitary n c0 hc0 * D ∈ diagRootGroup n (k + 1) := by
    rw [mem_diagRootGroup_iff_entries]
    refine ⟨(phaseUnitary_isDiagonal _ _).mul hD, ?_, ?_⟩
    · rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD, diagEntry_phaseUnitary]
      exact inv_mul_cancel₀ (hD.diagEntry_ne_zero 0)
    · intro x
      rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD, diagEntry_phaseUnitary,
        pow_succ', pow_mul]
      have hx := hpow x
      rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD2, diagEntry_phaseUnitary,
        sq, hD.diagEntry_mul hD, ← sq, hc_eq] at hx
      have hsq_eq : (c0 * diagEntry D x) ^ 2 = (diagEntry D 0 ^ 2)⁻¹ * diagEntry D x ^ 2 := by
        simp only [c0, mul_pow, inv_pow]
      rw [hsq_eq]
      exact hx
  exact hnot ((isDiagonal_inCliffordHierarchy_iff_exists_diagRoot hD).mpr
    ⟨c0, hc0, k + 1, by omega, hmem⟩)

/-! ### Multi-Controlled Phase Gates, $Z$-Rotations, and Cardinality Formula -/

/-- Multi-controlled phase gate $\Lambda^{|S|-1}(Z^{1/2^l})$ acting on a nonempty subset of wires
`S : Finset (Fin n)`: multiplies `|x⟩` by $\exp(i \pi / 2^l) = \zeta_{2^{l+1}}$ iff `S ⊆ bitSupp x`.
(main.tex:855–863). -/
noncomputable def multiCtrlZPow {n : ℕ} (S : Finset (Fin n)) (l : ℕ) : QubitUnitary n :=
  diagUnitary (fun x => if S ⊆ bitSupp x then zeta2Pow (l + 1) else 1) (fun x => by
    split_ifs
    · exact zeta2Pow_unit (l + 1)
    · simp)

/-- `multiCtrlZPow S l` is diagonal. -/
theorem multiCtrlZPow_isDiagonal {n : ℕ} (S : Finset (Fin n)) (l : ℕ) :
    IsDiagonal (multiCtrlZPow S l) :=
  diagUnitary_isDiagonal _ _

/-- Diagonal entry of `multiCtrlZPow S l`. -/
theorem diagEntry_multiCtrlZPow {n : ℕ} (S : Finset (Fin n)) (l : ℕ) (x : Fin n → Bool) :
    diagEntry (multiCtrlZPow S l) x = if S ⊆ bitSupp x then zeta2Pow (l + 1) else 1 :=
  diagEntry_diagUnitary _ _ x

/-- `multiCtrlZPow S l` equals `diagRootUnitary` of the monomial `2 ^ (S.card - 1) * x_S`
at level `l + S.card`. -/
theorem multiCtrlZPow_eq_diagRootUnitary {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) (l : ℕ) :
    multiCtrlZPow S l =
      diagRootUnitary (k := l + S.card)
        (mobiusEval (fun T =>
          if T = S then (2 : ZMod (2 ^ (l + S.card))) ^ (S.card - 1) else 0)) := by
  apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (diagRootUnitary_isDiagonal _)
  intro x
  rw [diagEntry_diagUnitary, diagEntry_diagRootUnitary]
  simp only [mobiusEval_eq, Finset.sum_ite_eq', Finset.mem_powerset]
  split_ifs with hsub
  · have heq : l + S.card = (l + 1) + (S.card - 1) := by have := hS.card_pos; omega
    have hpow : zmodRoot (l + S.card) ((2 : ZMod (2 ^ (l + S.card))) ^ (S.card - 1)) =
        zeta2Pow (l + 1) := by
      have hcast : ((2 : ZMod (2 ^ (l + S.card))) ^ (S.card - 1)) =
          ((2 ^ (S.card - 1) : ℕ) : ZMod (2 ^ (l + S.card))) := by push_cast; rfl
      rw [hcast, zmodRoot_natCast, zeta2Pow_eq, zeta2Pow_eq, ← Complex.exp_nat_mul]
      congr 1
      have hne : ((2 : ℂ) ^ (l + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hne2 : ((2 : ℂ) ^ (S.card - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      push_cast
      rw [heq, pow_add]
      field_simp [hne, hne2]
    exact hpow.symm
  · simp

/-- Exact hierarchy membership of $\Lambda^{|S|-1}(Z^{1/2^l})$: it lies in $\mathcal{D}_{l+|S|}^n$
(i.e. level $l + m + 1$ where $m = |S| - 1$ is the number of controls). -/
theorem multiCtrlZPow_mem_diagHierarchySet {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (l : ℕ) :
    multiCtrlZPow S l ∈ diagHierarchySet n (l + S.card) := by
  have hk : 1 ≤ l + S.card := by have := hS.card_pos; omega
  rw [multiCtrlZPow_eq_diagRootUnitary hS l, mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk]
  refine ⟨_, (isDiagHierarchyCoeff_iff _ _).mpr ⟨?_, fun T _ => ?_⟩, rfl⟩
  · simp only [mobiusEval_eq, bitSupp_zero, Finset.powerset_empty, Finset.sum_singleton]
    simp [hS.ne_empty.symm]
  · rw [mobiusCoeff_mobiusEval]
    split_ifs with hTS
    · subst hTS; exact dvd_refl _
    · exact dvd_zero _

/-- Sharpness of the level $l + |S|$: $\Lambda^{|S|-1}(Z^{1/2^l}) \notin \mathcal{D}_{l+|S|-1}^n$
whenever $l + |S| \ge 2$. -/
theorem multiCtrlZPow_not_mem_diagHierarchySet_pred {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (l : ℕ) (h2 : 2 ≤ l + S.card) :
    multiCtrlZPow S l ∉ diagHierarchySet n (l + S.card - 1) := by
  intro hmem
  have hk' : 1 ≤ l + S.card - 1 := by omega
  obtain ⟨k', hk'eq⟩ : ∃ k', l + S.card = k' + 1 := ⟨l + S.card - 1, by omega⟩
  have hpred : l + S.card - 1 = k' := by omega
  rw [hpred] at hmem hk'
  rcases (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk' _).mp hmem with ⟨g, hg, heq⟩
  have hg' := (isDiagHierarchyCoeff_iff k' g).mp hg
  rw [multiCtrlZPow_eq_diagRootUnitary hS l] at heq
  have heq' : diagRootUnitary (k := k' + 1)
      (mobiusEval (fun T => if T = S then (2 : ZMod (2 ^ (k' + 1))) ^ (S.card - 1) else 0)) =
      diagRootUnitary (k := k' + 1) (fun x => doubleLift k' (g x)) := by
    apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (diagRootUnitary_isDiagonal _)
    intro x
    have hx := congr_arg (fun U : QubitUnitary n => diagEntry U x) heq
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary] at hx
    rw [diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, zmodRoot_doubleLift, ← hx]
    have hgen : ∀ (m₁ m₂ : ℕ), m₁ = m₂ →
        zmodRoot m₁ (mobiusEval (fun T =>
          if T = S then (2 : ZMod (2 ^ m₁)) ^ (S.card - 1) else 0) x) =
        zmodRoot m₂ (mobiusEval (fun T =>
          if T = S then (2 : ZMod (2 ^ m₂)) ^ (S.card - 1) else 0) x) := by
      intro m₁ m₂ hm; subst hm; rfl
    exact hgen _ _ hk'eq.symm
  have hf_eq := diagRootUnitary_injective n (k' + 1) heq'
  have hmc := congr_arg (fun h => mobiusCoeff h S) hf_eq
  rw [mobiusCoeff_mobiusEval, mobiusCoeff_map] at hmc
  simp only [↓reduceIte] at hmc
  have hdvd : ((2 : ZMod (2 ^ (k' + 1))) ^ S.card) ∣
      ((2 : ZMod (2 ^ (k' + 1))) ^ (S.card - 1)) := by
    rw [hmc]
    have hcard : S.card = (S.card - 1) + 1 := by have := hS.card_pos; omega
    rw [hcard]
    exact (two_pow_succ_dvd_doubleLift_iff k' (S.card - 1) (mobiusCoeff g S)).mpr (hg'.2 S hS)
  rcases hdvd with ⟨c, hc⟩
  have hmod : (2 ^ (S.card - 1) : ℕ) ≡ 2 ^ S.card * c.val [MOD 2 ^ (k' + 1)] := by
    have : NeZero (2 ^ (k' + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hcast : ((2 ^ (S.card - 1) : ℕ) : ZMod (2 ^ (k' + 1))) =
        ((2 ^ S.card * c.val : ℕ) : ZMod (2 ^ (k' + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hc
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hdvd_nat : 2 ^ S.card ∣ 2 ^ (S.card - 1) := by
    have hS_le : S.card ≤ k' + 1 := by omega
    have hmodS : (2 ^ (S.card - 1) : ℕ) ≡ 2 ^ S.card * c.val [MOD 2 ^ S.card] :=
      hmod.of_dvd (pow_dvd_pow 2 hS_le)
    rw [Nat.ModEq, Nat.mul_mod_right] at hmodS
    exact Nat.dvd_of_mod_eq_zero hmodS
  have hle := Nat.le_of_dvd (pow_pos (by omega) _) hdvd_nat
  have hlt2 : 2 ^ (S.card - 1) < 2 ^ S.card :=
    Nat.pow_lt_pow_right (by omega) (by have := hS.card_pos; omega)
  omega

/-- Witness for Formalization Note on `main.tex:863`: the phase gate $S = \Lambda^0(Z^{1/2^1})$
lies in $\mathcal{CH}_2 \setminus \mathcal{CH}_1$ (level $l + m + 1 = 2$, whereas L863 prose
states $l + m = 1$). -/
theorem multiCtrlZPow_level_counterexample_S :
    multiCtrlZPow ({0} : Finset (Fin 1)) 1 ∈ cliffordHierarchy 1 2 ∧
      multiCtrlZPow ({0} : Finset (Fin 1)) 1 ∉ cliffordHierarchy 1 1 := by
  have hS : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  refine ⟨((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hS 1)).2.2, ?_⟩
  intro h1
  have hnot := multiCtrlZPow_not_mem_diagHierarchySet_pred hS 1 (by simp)
  apply hnot
  rw [mem_diagHierarchySet_iff]
  refine ⟨diagUnitary_isDiagonal _ _, ?_, h1⟩
  simp [multiCtrlZPow]

/-- Second witness for Formalization Note on `main.tex:863`: $CZ = \Lambda^1(Z^{1/2^0})$ lies in
$\mathcal{CH}_2 \setminus \mathcal{CH}_1$ (level $l + m + 1 = 2$, whereas L863 prose states
$l + m = 1$). -/
theorem multiCtrlZPow_level_counterexample_CZ :
    multiCtrlZPow ({0, 1} : Finset (Fin 2)) 0 ∈ cliffordHierarchy 2 2 ∧
      multiCtrlZPow ({0, 1} : Finset (Fin 2)) 0 ∉ cliffordHierarchy 2 1 := by
  have hS : ({0, 1} : Finset (Fin 2)).Nonempty := ⟨0, by simp⟩
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  refine ⟨by
    have h := ((mem_diagHierarchySet_iff _).mp (multiCtrlZPow_mem_diagHierarchySet hS 0)).2.2
    simpa [hcard] using h, ?_⟩
  intro h1
  have hnot := multiCtrlZPow_not_mem_diagHierarchySet_pred hS 0 (by omega)
  rw [hcard] at hnot
  apply hnot
  rw [mem_diagHierarchySet_iff]
  refine ⟨diagUnitary_isDiagonal _ _, ?_, h1⟩
  simp [multiCtrlZPow]

/-- $Z$-rotation unitary $\exp(i \frac{\alpha \pi}{2^k} Z_b)$ (main.tex Eq. L824). -/
noncomputable def zRotUnitary {n : ℕ} (k : ℕ) (α : ℤ) (b : Fin n → Bool) : QubitUnitary n :=
  diagUnitary
    (fun x => Complex.exp (Complex.I * (α : ℂ) * Real.pi / (2 ^ k : ℕ) * (signVal (b ⬝ᵥ x) : ℂ)))
    (fun x => by
      have hrew : Complex.I * (α : ℂ) * Real.pi / (2 ^ k : ℕ) * (signVal (b ⬝ᵥ x) : ℂ) =
          (((α : ℝ) * Real.pi / (2 ^ k : ℝ) * (signVal (b ⬝ᵥ x) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have hz : (((α : ℝ) * Real.pi / (2 ^ k : ℝ) * (signVal (b ⬝ᵥ x) : ℝ) : ℝ) : ℂ) *
          -Complex.I +
          (((α : ℝ) * Real.pi / (2 ^ k : ℝ) * (signVal (b ⬝ᵥ x) : ℝ) : ℝ) : ℂ) *
          Complex.I = 0 := by ring
      rw [hz, Complex.exp_zero])

/-- Every $Z$-rotation $\exp(i \frac{\alpha \pi}{2^k} Z_b)$ ($k \ge 1$) lies in $\mathcal{CH}_k$
(main.tex Eq. L824). -/
theorem zRotUnitary_mem_cliffordHierarchy {n k : ℕ} (hk : 1 ≤ k) (α : ℤ) (b : Fin n → Bool) :
    zRotUnitary k α b ∈ cliffordHierarchy n k := by
  let c : ℂ := Complex.exp (Complex.I * (α : ℂ) * Real.pi / (2 ^ k : ℕ))
  have hc : star c * c = 1 := by
    have hrew : Complex.I * (α : ℂ) * Real.pi / (2 ^ k : ℕ) =
        (((α : ℝ) * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [c, hrew, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    have hz : (((α : ℝ) * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * -Complex.I +
        (((α : ℝ) * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hz, Complex.exp_zero]
  let f : (Fin n → Bool) → ZMod (2 ^ k) := fun x => if b ⬝ᵥ x then (-α : ZMod (2 ^ k)) else 0
  have heq : zRotUnitary k α b = phaseUnitary n c hc * diagRootUnitary f := by
    apply IsDiagonal.ext (diagUnitary_isDiagonal _ _)
      ((phaseUnitary_isDiagonal _ _).mul (diagRootUnitary_isDiagonal f))
    intro x
    rw [diagEntry_diagUnitary,
      (phaseUnitary_isDiagonal _ _).diagEntry_mul (diagRootUnitary_isDiagonal f),
      diagEntry_phaseUnitary, diagEntry_diagRootUnitary]
    cases hb : b ⬝ᵥ x
    · simp [f, hb, signVal, c]
    · simp only [f, hb, ↓reduceIte, signVal, c]
      have hroot : zmodRoot k (-α : ZMod (2 ^ k)) =
          Complex.exp (-2 * Complex.I * (α : ℂ) * Real.pi / (2 ^ k : ℕ)) := by
        have hint : ∀ m : ℤ, zmodRoot k (m : ZMod (2 ^ k)) =
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 ^ k : ℕ)) := by
          intro m
          cases m with
          | ofNat r =>
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zmodRoot_natCast, zeta2Pow_eq,
              ← Complex.exp_nat_mul]
            congr 1; ring
          | negSucc r =>
            rw [Int.negSucc_eq, Int.cast_neg, zmodRoot_neg, Int.cast_add, Int.cast_natCast,
              Int.cast_one, ← Nat.cast_succ, zmodRoot_natCast, zeta2Pow_eq,
              ← Complex.exp_nat_mul, ← Complex.exp_neg]
            congr 1; push_cast; ring
        rw [← Int.cast_neg, hint (-α)]
        congr 1; push_cast; ring
      rw [hroot, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hf : IsDiagHierarchyCoeff k f := by
    have hdot_mc : ∀ S : Finset (Fin n), S.Nonempty →
        mobiusCoeff (fun x : Fin n → Bool => if b ⬝ᵥ x then (1 : ℤ) else 0) S =
          if S ⊆ bitSupp b then (-2 : ℤ) ^ (S.card - 1) else 0 := by
      intro S hS
      have hval : ∀ T : Finset (Fin n),
          (if b ⬝ᵥ bitInd T then (1 : ℤ) else 0) =
            (1 - (-1 : ℤ) ^ (T ∩ bitSupp b).card) / 2 := by
        intro T
        have hpar : b ⬝ᵥ bitInd T = decide (Odd (T ∩ bitSupp b).card) := by
          have hfold : ∀ (s : Finset (Fin n)),
              (∑ i ∈ s, b i * bitInd T i) =
                decide (Odd (s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card) := by
            intro s
            induction s using Finset.induction with
            | empty =>
              simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty]
              rfl
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, ih, Finset.filter_insert]
              by_cases him : i ∈ T ∧ i ∈ bitSupp b
              · rw [ite_eq_left him, Finset.card_insert_of_notMem (by simp [hi])]
                have hbi : b i = true := mem_bitSupp_iff.mp him.2
                have hti : bitInd T i = true := by rw [bitInd_apply, decide_eq_true him.1]
                rw [hbi, hti, bool_add_eq_xor]
                change (true ^^ decide (Odd _)) = decide (Odd (_ + 1))
                cases Nat.even_or_odd (s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card with
                | inl hev =>
                  have hodd : Odd ((s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card + 1) :=
                    hev.add_one
                  have hnot : ¬ Odd (s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card :=
                    Nat.not_odd_iff_even.mpr hev
                  rw [decide_eq_false hnot, decide_eq_true hodd]; rfl
                | inr hodd =>
                  have hev : Even ((s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card + 1) :=
                    hodd.add_one
                  have hnot : ¬ Odd ((s.filter (fun i => i ∈ T ∧ i ∈ bitSupp b)).card + 1) :=
                    Nat.not_odd_iff_even.mpr hev
                  rw [decide_eq_true hodd, decide_eq_false hnot]; rfl
              · rw [ite_eq_right him]
                have hzero : b i * bitInd T i = false := by
                  rw [bool_mul_eq_and]
                  by_cases ht : i ∈ T
                  · have hnb : i ∉ bitSupp b := fun hb => him ⟨ht, hb⟩
                    have hbf : b i = false := Bool.eq_false_iff.mpr (mt mem_bitSupp_iff.mpr hnb)
                    simp [hbf]
                  · simp [bitInd_apply, ht]
                rw [hzero, bool_add_eq_xor, Bool.false_xor]
          rw [dotProduct, hfold Finset.univ]
          have hset : Finset.univ.filter (fun i => i ∈ T ∧ i ∈ bitSupp b) = T ∩ bitSupp b := by
            ext i; simp [Finset.mem_inter]
          rw [hset]
        rw [hpar]
        cases Nat.even_or_odd (T ∩ bitSupp b).card with
        | inl hev =>
          have hnot : ¬ Odd (T ∩ bitSupp b).card := Nat.not_odd_iff_even.mpr hev
          rw [decide_eq_false hnot, Even.neg_one_pow hev]; norm_num
        | inr hodd =>
          rw [decide_eq_true hodd, Odd.neg_one_pow hodd]; norm_num
      -- Compute `2 * mobiusCoeff` in `ℤ` cleanly!
      have h2eq : (2 : ℤ) * mobiusCoeff (fun x => if b ⬝ᵥ x then (1 : ℤ) else 0) S =
          if S ⊆ bitSupp b then 2 * (-2 : ℤ) ^ (S.card - 1) else 0 := by
        simp only [mobiusCoeff_eq, zsmul_eq_mul, Int.cast_id, Finset.mul_sum]
        have hterm : ∀ T ∈ S.powerset,
            2 * ((-1 : ℤ) ^ (S.card - T.card) * (if b ⬝ᵥ bitInd T then 1 else 0)) =
            (-1 : ℤ) ^ (S.card - T.card) - (-1 : ℤ) ^ (S.card - T.card) *
              (-1 : ℤ) ^ (T ∩ bitSupp b).card := by
          intro T _
          have h2v : (2 : ℤ) * (if b ⬝ᵥ bitInd T then (1 : ℤ) else 0) =
              1 - (-1 : ℤ) ^ (T ∩ bitSupp b).card := by
            rw [hval T]
            cases Nat.even_or_odd (T ∩ bitSupp b).card with
            | inl hev => rw [Even.neg_one_pow hev]; norm_num
            | inr hodd => rw [Odd.neg_one_pow hodd]; norm_num
          calc 2 * ((-1 : ℤ) ^ (S.card - T.card) * (if b ⬝ᵥ bitInd T then 1 else 0))
              = (-1 : ℤ) ^ (S.card - T.card) *
                  (2 * (if b ⬝ᵥ bitInd T then (1 : ℤ) else 0)) := by ring
            _ = (-1 : ℤ) ^ (S.card - T.card) * (1 - (-1 : ℤ) ^ (T ∩ bitSupp b).card) := by
                  rw [h2v]
            _ = _ := by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        have hsum1 : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = 0 := by
          have heq' : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) =
              (-1 : ℤ) ^ S.card * ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [Finset.mem_powerset] at hT
            have hle : T.card ≤ S.card := Finset.card_le_card hT
            rw [← pow_add]
            have hpar : S.card + T.card = (S.card - T.card) + 2 * T.card := by omega
            rw [hpar, pow_add, pow_mul]; norm_num
          rw [heq', Finset.sum_powerset_neg_one_pow_card_of_nonempty hS, mul_zero]
        rw [hsum1, zero_sub]
        have hprod : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
            (-1 : ℤ) ^ (T ∩ bitSupp b).card =
            ∏ i ∈ S, ((-1 : ℤ) + if i ∈ bitSupp b then -1 else 1) := by
          rw [Finset.prod_add]
          have hrew : ∑ T ∈ S.powerset,
              (∏ i ∈ T, (-1 : ℤ)) * (∏ i ∈ S \ T, if i ∈ bitSupp b then (-1 : ℤ) else 1) =
              ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
                (-1 : ℤ) ^ (T ∩ bitSupp b).card := by
            refine Finset.sum_bij (fun U _ => S \ U) ?_ ?_ ?_ ?_
            · intro U hU
              rw [Finset.mem_powerset] at hU ⊢; exact Finset.sdiff_subset
            · intro U₁ hU₁ U₂ hU₂ hEq
              rw [Finset.mem_powerset] at hU₁ hU₂
              rw [← Finset.sdiff_sdiff_eq_self hU₁, ← Finset.sdiff_sdiff_eq_self hU₂, hEq]
            · intro T hT
              rw [Finset.mem_powerset] at hT
              exact ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
                Finset.sdiff_sdiff_eq_self hT⟩
            · intro U hU
              rw [Finset.mem_powerset] at hU
              have hcardU : S.card - (S \ U).card = U.card := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU]
                have := Finset.card_le_card hU; omega
              rw [hcardU, Finset.prod_const]
              congr 1
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
                Finset.filter_mem_eq_inter]
          exact hrew.symm
        rw [hprod]
        split_ifs with hsub
        · have hall : ∏ i ∈ S, ((-1 : ℤ) + if i ∈ bitSupp b then -1 else 1) =
              (-2 : ℤ) ^ S.card := by
            calc ∏ i ∈ S, ((-1 : ℤ) + if i ∈ bitSupp b then -1 else 1)
                = ∏ _i ∈ S, (-2 : ℤ) := Finset.prod_congr rfl fun i hi => by
                    rw [ite_eq_left (hsub hi)]; norm_num
              _ = (-2 : ℤ) ^ S.card := Finset.prod_const _
          rw [hall]
          have hpos : S.card = (S.card - 1) + 1 := by have := hS.card_pos; omega
          conv_lhs => rw [hpos, pow_succ]
          ring
        · rw [Finset.not_subset] at hsub
          rcases hsub with ⟨i, hiS, hib⟩
          have hz : ∏ j ∈ S, ((-1 : ℤ) + if j ∈ bitSupp b then -1 else 1) = 0 :=
            Finset.prod_eq_zero hiS (by simp [hib])
          rw [hz, neg_zero]
      split_ifs at h2eq ⊢ with hsub
      · exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2eq
      · exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by simpa using h2eq)
    rw [isDiagHierarchyCoeff_iff]
    refine ⟨by
      have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
        simp only [dotProduct]
        apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
      simp [f, hdot], fun S hS => ?_⟩
    let φ : ℤ →+ ZMod (2 ^ k) :=
      { toFun := fun z => (-α : ZMod (2 ^ k)) * (z : ZMod (2 ^ k))
        map_zero' := by simp
        map_add' := fun x y => by push_cast; ring }
    have hf_eq : f = fun x => φ (if b ⬝ᵥ x then (1 : ℤ) else 0) := by
      ext x; cases hbx : b ⬝ᵥ x <;> simp [f, φ, hbx]
    rw [hf_eq, mobiusCoeff_map, hdot_mc S hS]
    split_ifs with hsub
    · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_pow, Int.cast_neg,
        Int.cast_ofNat]
      refine ⟨(-α : ZMod (2 ^ k)) * (-1 : ZMod (2 ^ k)) ^ (S.card - 1), ?_⟩
      rw [mul_comm ((2 : ZMod (2 ^ k)) ^ (S.card - 1)), mul_assoc, ← mul_pow]
      ring
    · simp [φ]
  rw [heq]
  have hdiag_mem : diagRootUnitary f ∈ cliffordHierarchy n k :=
    ((mem_diagHierarchySet_iff _).mp
      ((mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk _).mpr ⟨f, hf, rfl⟩)).2.2
  by_cases h2 : 2 ≤ k
  · exact (phaseUnitary_mul_mem_cliffordHierarchy_iff h2 _ _ _).mpr hdiag_mem
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [mem_cliffordHierarchy_one_iff] at hdiag_mem ⊢
    -- At `k = 1`, `c = exp(I * α * π / 2) = I ^ α ∈ {±1, ±i}`!
    have hph : phaseUnitary n c hc = pauliPhaseUnitary n (α : ZMod 4) := by
      apply Subtype.ext
      have hc_eq : c = Complex.I ^ (α : ZMod 4).val := by
        rw [← zmodRoot_two_apply]
        have hint : ∀ m : ℤ, zmodRoot 2 (m : ZMod 4) =
            Complex.exp (Complex.I * (m : ℂ) * Real.pi / 2) := by
          intro m
          cases m with
          | ofNat r =>
            rw [Int.ofNat_eq_natCast, Int.cast_natCast, zmodRoot_natCast, zeta2Pow_eq,
              ← Complex.exp_nat_mul]
            congr 1; push_cast; ring
          | negSucc r =>
            rw [Int.negSucc_eq, Int.cast_neg, zmodRoot_neg, Int.cast_add, Int.cast_natCast,
              Int.cast_one, ← Nat.cast_succ, zmodRoot_natCast, zeta2Pow_eq,
              ← Complex.exp_nat_mul, ← Complex.exp_neg]
            congr 1; push_cast; ring
        rw [hint α]
        simp only [c, pow_one, Nat.cast_ofNat]
      simp [phaseUnitary_val, pauliPhaseUnitary_val, hc_eq]
    rw [hph]
    exact (pauliGroup n).mul_mem (pauliPhaseUnitary_mem_pauliGroup n _) hdiag_mem

/-- **Cardinality Formula (main.tex Eq. L866)**:
$|\mathcal{D}_k^n| = \prod_{j=0}^{\min(k-1, n-1)} (2^{k-j})^{\binom{n}{j+1}}$
(written over `j ∈ Finset.range (min k n)` so it holds cleanly for all $n \ge 0$ and $k \ge 1$). -/
theorem card_diagHierarchyGroup (n k : ℕ) (hk : 1 ≤ k) :
    Nat.card (diagHierarchyGroup n k hk) =
      ∏ j ∈ Finset.range (min k n), (2 ^ (k - j)) ^ (n.choose (j + 1)) := by
  classical
  -- Bijection between `diagHierarchyGroup n k hk` and the dependent product of valid Möbius coeffs
  let ValidCoeff := ∀ S : { S : Finset (Fin n) // S.Nonempty },
    { c : ZMod (2 ^ k) // ((2 : ZMod (2 ^ k)) ^ (S.1.card - 1)) ∣ c }
  let e : diagHierarchyGroup n k hk ≃ ValidCoeff :=
    { toFun := fun D =>
        let h := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D.1).mp D.2
        fun S => ⟨mobiusCoeff h.choose S.1,
          ((isDiagHierarchyCoeff_iff k h.choose).mp h.choose_spec.1).2 S.1 S.2⟩
      invFun := fun v =>
        let c : Finset (Fin n) → ZMod (2 ^ k) := fun S =>
          if hS : S.Nonempty then (v ⟨S, hS⟩).1 else 0
        let f : (Fin n → Bool) → ZMod (2 ^ k) := mobiusEval c
        ⟨diagRootUnitary f, (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk _).mpr
          ⟨f, (isDiagHierarchyCoeff_iff k f).mpr ⟨by simp [f, mobiusEval_eq, c], fun S hS => by
            rw [mobiusCoeff_mobiusEval]; simp [c, hS, (v ⟨S, hS⟩).2]⟩, rfl⟩⟩
      left_inv := fun D => by
        apply Subtype.ext
        have h := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk D.1).mp D.2
        have hD : D.1 = diagRootUnitary h.choose := h.choose_spec.2
        have h0 : h.choose 0 = 0 := ((isDiagHierarchyCoeff_iff k h.choose).mp h.choose_spec.1).1
        dsimp only
        conv_rhs => rw [hD]
        congr 1; ext x
        rw [← mobiusEval_mobiusCoeff h.choose x, mobiusEval_eq, mobiusEval_eq]
        refine Finset.sum_congr rfl fun S _ => ?_
        rcases S.eq_empty_or_nonempty with rfl | hS
        · simp [h0]
        · simp [hS]
      right_inv := fun v => by
        funext S
        apply Subtype.ext
        have h := (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk _).mp
          (by
            let c : Finset (Fin n) → ZMod (2 ^ k) := fun T =>
              if hT : T.Nonempty then (v ⟨T, hT⟩).1 else 0
            exact (mem_diagHierarchySet_iff_isDiagHierarchyCoeff hk
              (diagRootUnitary (mobiusEval c))).mpr
              ⟨mobiusEval c, (isDiagHierarchyCoeff_iff k _).mpr
                ⟨by simp [mobiusEval_eq, c], fun T hT => by
                  rw [mobiusCoeff_mobiusEval]; simp [c, hT, (v ⟨T, hT⟩).2]⟩, rfl⟩)
        have hfeq : h.choose = mobiusEval (fun T => if hT : T.Nonempty then (v ⟨T, hT⟩).1 else 0) :=
          diagRootUnitary_injective n k h.choose_spec.2.symm
        simp only [hfeq, mobiusCoeff_mobiusEval, dite_eq_left S.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hcard_dvd : ∀ m : ℕ,
      Fintype.card { c : ZMod (2 ^ k) // ((2 : ZMod (2 ^ k)) ^ m) ∣ c } =
        if m < k then 2 ^ (k - m) else 1 := by
    intro m
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
    split_ifs with hlt
    · have : NeZero (2 ^ (k - m)) := ⟨pow_ne_zero _ two_ne_zero⟩
      let φ : ZMod (2 ^ (k - m)) → { c : ZMod (2 ^ k) // ((2 : ZMod (2 ^ k)) ^ m) ∣ c } :=
        fun a => ⟨(2 : ZMod (2 ^ k)) ^ m * (a.val : ZMod (2 ^ k)), dvd_mul_right _ _⟩
      have hbij : Function.Bijective φ := by
        constructor
        · intro a b hab
          have h1 := congr_arg Subtype.val hab
          have hcast : ((2 ^ m * a.val : ℕ) : ZMod (2 ^ k)) =
              ((2 ^ m * b.val : ℕ) : ZMod (2 ^ k)) := by
            simpa [φ] using h1
          have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
          have hkeq : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hkeq, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
          have hmod' : a.val % 2 ^ (k - m) = b.val % 2 ^ (k - m) :=
            Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) m) hmod
          rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at hmod'
          exact (ZMod.val_injective (2 ^ (k - m))) hmod'
        · rintro ⟨c, ⟨d, rfl⟩⟩
          refine ⟨(d.val : ZMod (2 ^ (k - m))), Subtype.ext ?_⟩
          have hmod : (d.val : ZMod (2 ^ (k - m))).val ≡ d.val [MOD 2 ^ (k - m)] := by
            rw [ZMod.val_natCast]; exact Nat.mod_modEq _ _
          have hmod2 : 2 ^ m * (d.val : ZMod (2 ^ (k - m))).val ≡ 2 ^ m * d.val [MOD 2 ^ k] := by
            have hkeq : 2 ^ m * 2 ^ (k - m) = 2 ^ k := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hm := Nat.ModEq.mul_left' (2 ^ m) hmod
            rwa [hkeq] at hm
          have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
          simpa [φ, ZMod.natCast_zmod_val] using hcast
      rw [← Fintype.card_of_bijective hbij, ZMod.card]
    · have hz : ((2 : ZMod (2 ^ k)) ^ m) = 0 := by
        have hcast : ((2 : ZMod (2 ^ k)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ k)) := by push_cast; rfl
        rw [hcast, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow 2 (by omega)
      have : Unique { c : ZMod (2 ^ k) // ((2 : ZMod (2 ^ k)) ^ m) ∣ c } :=
        { default := ⟨0, dvd_zero _⟩
          uniq := fun ⟨c, hc⟩ => Subtype.ext (by rw [hz, zero_dvd_iff] at hc; exact hc) }
      exact Fintype.card_unique
  simp_rw [hcard_dvd]
  -- Group nonempty subsets by `j = S.card - 1`
  have hreidx : ∏ S : { S : Finset (Fin n) // S.Nonempty },
      (if S.1.card - 1 < k then 2 ^ (k - (S.1.card - 1)) else 1) =
      ∏ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        (if S.card - 1 < k then 2 ^ (k - (S.card - 1)) else 1) := by
    refine Finset.prod_bij (fun S _ => S.1)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hreidx]
  have hfiber :
      ∏ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        (if S.card - 1 < k then 2 ^ (k - (S.card - 1)) else 1) =
      ∏ j ∈ Finset.range n,
        ∏ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter
            (fun S => S.card - 1 = j),
          (if S.card - 1 < k then 2 ^ (k - (S.card - 1)) else 1) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card - 1)
      (t := Finset.range n)]
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.mem_range]
    have hpos := hS.card_pos
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  rw [hfiber]
  have hinner : ∀ j ∈ Finset.range n,
      ∏ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter
          (fun S => S.card - 1 = j),
        (if S.card - 1 < k then 2 ^ (k - (S.card - 1)) else 1) =
      if j < k then (2 ^ (k - j)) ^ (n.choose (j + 1)) else 1 := by
    intro j hj
    have hset : (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter
        (fun S => S.card - 1 = j) = Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨hSne, hcard⟩; have := hSne.card_pos; omega
      · intro hcard; exact ⟨Finset.card_pos.mp (by omega), by omega⟩
    rw [hset]
    have hconst : ∀ S ∈ Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin n)),
        (if S.card - 1 < k then 2 ^ (k - (S.card - 1)) else 1) =
        if j < k then 2 ^ (k - j) else 1 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      simp [hS.2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl hinner]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]

/-! ### Level-3 Monomial Gate Necessary Conditions -/

/-- If a monomial gate `permUnitaryHom n σ * D` lies in the Clifford group $\mathcal{CH}_2$,
then BOTH `permUnitaryHom n σ ∈ cliffordGroup n` AND `D ∈ cliffordGroup n`. -/
theorem monomial_mem_cliffordGroup_iff {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hD : IsDiagonal D) :
    permUnitaryHom n σ * D ∈ cliffordGroup n ↔
      permUnitaryHom n σ ∈ cliffordGroup n ∧ D ∈ cliffordGroup n := by
  constructor
  · intro hC
    have hσ_aff : σ ∈ affinePermSubgroup n := by
      suffices hinv : σ⁻¹ ∈ affinePermSubgroup n by
        simpa using (affinePermSubgroup n).inv_mem hinv
      rw [mem_affinePermSubgroup_iff, isAffineMap_iff]
      intro x y
      ext i
      have hZi : (permUnitaryHom n σ * D) * pauliZUnitary (singleBit i) *
          (permUnitaryHom n σ * D)⁻¹ ∈ pauliGroup n :=
        (mem_cliffordGroup_iff_forall_pauli _).mp hC _ (pauliZUnitary_mem_pauliGroup _)
      have hcomm : (permUnitaryHom n σ * D) * pauliZUnitary (singleBit i) *
          (permUnitaryHom n σ * D)⁻¹ =
          permUnitaryHom n σ * pauliZUnitary (singleBit i) * (permUnitaryHom n σ)⁻¹ := by
        have hc : D * pauliZUnitary (singleBit i) = pauliZUnitary (singleBit i) * D :=
          hD.mul_comm (pauliZUnitary_isDiagonal _)
        calc (permUnitaryHom n σ * D) * pauliZUnitary (singleBit i) *
              (permUnitaryHom n σ * D)⁻¹
            = permUnitaryHom n σ * (D * pauliZUnitary (singleBit i)) * D⁻¹ *
                (permUnitaryHom n σ)⁻¹ := by group
          _ = permUnitaryHom n σ * (pauliZUnitary (singleBit i) * D) * D⁻¹ *
                (permUnitaryHom n σ)⁻¹ := by rw [hc]
          _ = _ := by group
      rw [hcomm] at hZi
      rcases (mem_pauliGroup_iff _).mp hZi with ⟨r, a, c, hrc⟩
      have hdiag : IsDiagonal (permUnitaryHom n σ * pauliZUnitary (singleBit i) *
          (permUnitaryHom n σ)⁻¹) :=
        (pauliZUnitary_isDiagonal _).conj_perm σ
      have ha0 : a = 0 := by
        by_contra hane
        have h0 : (permUnitaryHom n σ * pauliZUnitary (singleBit i) *
            (permUnitaryHom n σ)⁻¹).1 0 a = 0 := by
          rw [hdiag.val_eq_diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hane)]
        rw [hrc, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
          Cslib.Quantum.pauliString_apply, zero_add] at h0
        simp only [↓reduceIte] at h0
        have h1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        have h2 : (signVal (c ⬝ᵥ a) : ℂ) ≠ 0 := by cases c ⬝ᵥ a <;> simp [signVal]
        exact mul_ne_zero h1 h2 h0
      subst ha0
      have hentry : ∀ u : Fin n → Bool,
          (signVal (σ⁻¹ u i) : ℂ) = Complex.I ^ r.val * (signVal (c ⬝ᵥ u) : ℂ) := by
        intro u
        have h := congr_arg (fun M : QubitUnitary n => diagEntry M u) hrc
        rw [diagEntry_conj_perm] at h
        have hL : diagEntry (pauliZUnitary (singleBit i)) (σ⁻¹ u) =
            (signVal (σ⁻¹ u i) : ℂ) := by
          rw [diagEntry_pauliZUnitary]
          have hdot : singleBit i ⬝ᵥ σ⁻¹ u = σ⁻¹ u i := by
            simp only [dotProduct]
            rw [Finset.sum_eq_single i]
            · have hs : singleBit i i = true := by rw [← bitInd_singleton, bitInd_apply]; simp
              rw [hs, bool_mul_eq_and, Bool.true_and]
            · intro j _ hji
              have hs : singleBit i j = false := by
                rw [← bitInd_singleton, bitInd_apply]; simp [hji]
              rw [hs, bool_mul_eq_and, Bool.false_and]; rfl
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hdot]
        have hR : diagEntry (pauliPhaseUnitary n r * pauliStringUnitary 0 c) u =
            Complex.I ^ r.val * (signVal (c ⬝ᵥ u) : ℂ) := by
          rw [pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul,
            (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal c),
            diagEntry_pauliPhaseUnitary, diagEntry_pauliZUnitary]
        rw [hL, hR] at h
        exact h
      have h0 := hentry 0
      have hdot0 : c ⬝ᵥ (0 : Fin n → Bool) = false := by
        simp only [dotProduct]
        apply Finset.sum_eq_zero; intro j _; cases c j <;> rfl
      rw [hdot0, signVal_false, Complex.ofReal_one, mul_one] at h0
      have hrel : ∀ u : Fin n → Bool, σ⁻¹ u i = ((σ⁻¹ 0 i) ^^ (c ⬝ᵥ u)) := by
        intro u
        have hu := hentry u
        rw [← h0, ← Complex.ofReal_mul, ← signVal_xor] at hu
        have hreal := Complex.ofReal_injective hu
        by_contra hne
        cases h1 : σ⁻¹ u i <;> cases h2 : (σ⁻¹ 0 i ^^ c ⬝ᵥ u) <;>
          (rw [h1, h2] at hreal hne;
           first | exact hne rfl
                 | (simp only [signVal, Bool.false_eq_true, ↓reduceIte] at hreal;
                    norm_num at hreal))
      simp only [Pi.add_apply, bool_add_eq_xor]
      rw [hrel (x + y), hrel x, hrel y, dotProduct_add_bool c x y]
      cases σ⁻¹ 0 i <;> cases c ⬝ᵥ x <;> cases c ⬝ᵥ y <;> rfl
    have hP : permUnitaryHom n σ ∈ cliffordGroup n :=
      (mem_cliffordGroup_perm_iff_isAffineMap σ).mpr hσ_aff
    have hDC : D ∈ cliffordGroup n := by
      have hmul := (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hP) hC
      simpa using hmul
    exact ⟨hP, hDC⟩
  · rintro ⟨hP, hDC⟩
    exact (cliffordGroup n).mul_mem hP hDC

/-- **Anderson (2024) Appendix A necessity (cited at main.tex:174)** + level-3 exponent restriction:
if `permUnitaryHom n σ * D ∈ cliffordHierarchy n 3` with `D` diagonal, then:
1. `permUnitaryHom n σ ∈ cliffordHierarchy n 3`, AND
2. up to a global phase `c`, `D = diagRootUnitary f` (`f : (Fin n → Bool) → ZMod 8`, `f 0 = 0`)
   with `2 ∣ mobiusCoeff f S` for all `|S| ≥ 2` (so in particular `c * D ∈ Diag_3^n`!). -/
theorem monomial_mem_cliffordHierarchy_three {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {D : QubitUnitary n} (hD : IsDiagonal D)
    (hCH : permUnitaryHom n σ * D ∈ cliffordHierarchy n 3) :
    permUnitaryHom n σ ∈ cliffordHierarchy n 3 ∧
      ∃ (c : ℂ) (hc : star c * c = 1) (f : (Fin n → Bool) → ZMod (2 ^ 3)),
        f 0 = 0 ∧ (∀ S : Finset (Fin n), 2 ≤ S.card → (2 : ZMod (2 ^ 3)) ∣ mobiusCoeff f S) ∧
        phaseUnitary n c hc * D = diagRootUnitary f := by
  have hP_and_D : ∀ a : Fin n → Bool,
      permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n ∧
      permUnitaryHom n σ * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) *
        (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n := by
    intro a
    have hX : (permUnitaryHom n σ * D) * pauliXUnitary a * (permUnitaryHom n σ * D)⁻¹ ∈
        cliffordGroup n := by
      rw [mem_cliffordGroup_iff]
      exact (mem_cliffordHierarchy_succ_iff (by omega) _).mp hCH
        (pauliXUnitary a) (pauliXUnitary_mem_pauliGroup a)
    let τ : Equiv.Perm (Fin n → Bool) := σ * Equiv.addRight a * σ⁻¹
    let E : QubitUnitary n :=
      permUnitaryHom n σ * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) * (permUnitaryHom n σ)⁻¹
    have hE_diag : IsDiagonal E := by
      have h1 : pauliXUnitary a * D * pauliXUnitary a =
          pauliXUnitary a * D * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
      have h2 : IsDiagonal (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) := by
        rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact (hD.conj_perm _).mul hD.inv
      exact h2.conj_perm σ
    have hfac : (permUnitaryHom n σ * D) * pauliXUnitary a * (permUnitaryHom n σ * D)⁻¹ =
        permUnitaryHom n τ * E := by
      have hX2 : pauliXUnitary a * pauliXUnitary a = 1 := pauliXUnitary_mul_self a
      simp only [τ, E, map_mul, map_inv, ← pauliXUnitary_eq_permUnitaryHom]
      calc (permUnitaryHom n σ * D) * pauliXUnitary a * (permUnitaryHom n σ * D)⁻¹
          = permUnitaryHom n σ * ((pauliXUnitary a * pauliXUnitary a) * D *
              pauliXUnitary a * D⁻¹) * (permUnitaryHom n σ)⁻¹ := by rw [hX2, one_mul]; group
        _ = _ := by group
    rw [hfac] at hX
    have hboth := (monomial_mem_cliffordGroup_iff τ hE_diag).mp hX
    simpa [τ, E, pauliXUnitary_eq_permUnitaryHom] using hboth
  have hP3 : permUnitaryHom n σ ∈ cliffordHierarchy n 3 := by
    rw [mem_cliffordHierarchy_succ_iff_pauliString (by omega)]
    intro a b
    rw [← mem_cliffordGroup_iff]
    have hZb : permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹ ∈
        cliffordGroup n := by
      have hcomm : (permUnitaryHom n σ * D) * pauliZUnitary b * (permUnitaryHom n σ * D)⁻¹ =
          permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹ := by
        have hc := hD.mul_comm (pauliZUnitary_isDiagonal b)
        calc (permUnitaryHom n σ * D) * pauliZUnitary b * (permUnitaryHom n σ * D)⁻¹
            = permUnitaryHom n σ * (D * pauliZUnitary b) * D⁻¹ * (permUnitaryHom n σ)⁻¹ := by
                group
          _ = permUnitaryHom n σ * (pauliZUnitary b * D) * D⁻¹ * (permUnitaryHom n σ)⁻¹ := by
                rw [hc]
          _ = _ := by group
      rw [← hcomm, mem_cliffordGroup_iff]
      exact (mem_cliffordHierarchy_succ_iff (by omega) _).mp hCH
        (pauliZUnitary b) (pauliZUnitary_mem_pauliGroup b)
    have hsplit : permUnitaryHom n σ * pauliStringUnitary a b * (permUnitaryHom n σ)⁻¹ =
        (permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹) *
        (permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹) := by
      rw [pauliStringUnitary_eq_mul]; group
    rw [hsplit]
    exact (cliffordGroup n).mul_mem (hP_and_D a).1 hZb
  -- Now normalize `D` by `c = (diagEntry D 0)⁻¹` and show `D₀ = phase c * D` has 8th-root entries
  -- and even Möbius coeffs for `|S| ≥ 2`!
  let c : ℂ := (diagEntry D 0)⁻¹
  have hc : star c * c = 1 := by
    have h1 := hD.star_mul_diagEntry 0
    simp only [c, star_inv₀, ← mul_inv, h1, inv_one]
  let D₀ : QubitUnitary n := phaseUnitary n c hc * D
  have hD₀_diag : IsDiagonal D₀ := (phaseUnitary_isDiagonal _ _).mul hD
  have hD₀_zero : diagEntry D₀ 0 = 1 := by
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD, diagEntry_phaseUnitary]
    exact inv_mul_cancel₀ (hD.diagEntry_ne_zero 0)
  have hE_root2 : ∀ a : Fin n → Bool,
      ∃ (u : ℂ) (hu : star u * u = 1),
        phaseUnitary n u hu * (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) ∈
          diagRootGroup n 2 := by
    intro a
    have hEC : permUnitaryHom n σ * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) *
        (permUnitaryHom n σ)⁻¹ ∈ cliffordGroup n := (hP_and_D a).2
    have hED₀ : pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹ =
        pauliXUnitary a * D * pauliXUnitary a * D⁻¹ := by
      have hcomm : pauliXUnitary a * phaseUnitary n c hc = phaseUnitary n c hc * pauliXUnitary a :=
        (phaseUnitary_mul_comm c hc _).symm
      calc pauliXUnitary a * (phaseUnitary n c hc * D) * pauliXUnitary a *
            (phaseUnitary n c hc * D)⁻¹
          = (pauliXUnitary a * phaseUnitary n c hc) * D * pauliXUnitary a *
              (D⁻¹ * (phaseUnitary n c hc)⁻¹) := by rw [_root_.mul_inv_rev]; group
        _ = (phaseUnitary n c hc * pauliXUnitary a) * D * pauliXUnitary a * D⁻¹ *
              (phaseUnitary n c hc)⁻¹ := by rw [hcomm]; group
        _ = phaseUnitary n c hc * (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) *
              (phaseUnitary n c hc)⁻¹ := by group
        _ = (pauliXUnitary a * D * pauliXUnitary a * D⁻¹) *
              (phaseUnitary n c hc * (phaseUnitary n c hc)⁻¹) := by
              rw [phaseUnitary_mul_comm]; group
        _ = _ := by rw [mul_inv_cancel, mul_one]
    rw [← hED₀] at hEC
    have hEdiag : IsDiagonal (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) := by
      have h1 : pauliXUnitary a * D₀ * pauliXUnitary a =
          pauliXUnitary a * D₀ * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
      rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact (hD₀_diag.conj_perm _).mul hD₀_diag.inv
    rcases exists_phase_mem_diagHierarchySet (by omega : 1 ≤ 2) (hEdiag.conj_perm σ)
        ((mem_cliffordGroup_iff _).mp hEC) with ⟨v, hv, hmem2⟩
    have hroot2 := diagHierarchySet_subset_diagRootGroup n 2 (by omega) hmem2
    rcases diagRootGroup_conj_perm_phase σ⁻¹ hroot2 with ⟨w, hw, hback⟩
    have hwv : star (w * v) * (w * v) = 1 := by
      rw [star_mul']
      calc star w * star v * (w * v) = (star w * w) * (star v * v) := by ring
        _ = 1 := by rw [hw, hv, mul_one]
    have hcomb : phaseUnitary n w hw *
        (permUnitaryHom n σ⁻¹ *
          (phaseUnitary n v hv *
            (permUnitaryHom n σ * (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) *
              (permUnitaryHom n σ)⁻¹)) * (permUnitaryHom n σ⁻¹)⁻¹) =
        phaseUnitary n (w * v) hwv *
          (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) := by
      rw [← phaseUnitary_mul w v hw hv, map_inv]
      calc phaseUnitary n w hw *
            ((permUnitaryHom n σ)⁻¹ *
              (phaseUnitary n v hv *
                (permUnitaryHom n σ * (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) *
                  (permUnitaryHom n σ)⁻¹)) * ((permUnitaryHom n σ)⁻¹)⁻¹)
          = phaseUnitary n w hw *
            (((permUnitaryHom n σ)⁻¹ * phaseUnitary n v hv) *
              (permUnitaryHom n σ * (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) *
                (permUnitaryHom n σ)⁻¹) * permUnitaryHom n σ) := by rw [inv_inv]; group
        _ = phaseUnitary n w hw *
            ((phaseUnitary n v hv * (permUnitaryHom n σ)⁻¹) *
              (permUnitaryHom n σ * (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) *
                (permUnitaryHom n σ)⁻¹) * permUnitaryHom n σ) := by
              rw [← phaseUnitary_mul_comm v hv (permUnitaryHom n σ)⁻¹]
        _ = _ := by group
    rw [hcomb] at hback
    exact ⟨w * v, hwv, hback⟩
  have hD₀_8 : D₀ ∈ diagRootGroup n 3 := by
    rw [mem_diagRootGroup_iff_entries]
    refine ⟨hD₀_diag, hD₀_zero, fun a => ?_⟩
    rcases hE_root2 a with ⟨u, hu, hmem_e⟩
    rcases (mem_diagRootGroup_iff_entries _).mp hmem_e with ⟨hdiag', h0', hpow'⟩
    have hEdiag : IsDiagonal (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) := by
      have h1 : pauliXUnitary a * D₀ * pauliXUnitary a =
          pauliXUnitary a * D₀ * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
      rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact (hD₀_diag.conj_perm _).mul hD₀_diag.inv
    have hentry : ∀ x, diagEntry (pauliXUnitary a * D₀ * pauliXUnitary a * D₀⁻¹) x =
        diagEntry D₀ (x + a) * (diagEntry D₀ x)⁻¹ := by
      intro x
      have h1 : pauliXUnitary a * D₀ * pauliXUnitary a =
          pauliXUnitary a * D₀ * (pauliXUnitary a)⁻¹ := by rw [pauliXUnitary_inv]
      have h2 : IsDiagonal (pauliXUnitary a * D₀ * pauliXUnitary a) := by
        rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact hD₀_diag.conj_perm _
      rw [h2.diagEntry_mul hD₀_diag.inv, h1, pauliXUnitary_eq_permUnitaryHom,
        diagEntry_conj_perm, hD₀_diag.diagEntry_inv]
      have hinv : (Equiv.addRight a)⁻¹ x = x + a := by
        change Equiv.addRight (-a) x = x + a
        have hneg : (-a : Fin n → Bool) = a := by
          ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
        simp [Equiv.addRight, hneg]
      rw [hinv]
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hEdiag, diagEntry_phaseUnitary,
      hentry 0, zero_add, hD₀_zero, inv_one, mul_one] at h0'
    have hu_eq : u = (diagEntry D₀ a)⁻¹ := eq_inv_of_mul_eq_one_left h0'
    have ha := hpow' a
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hEdiag, diagEntry_phaseUnitary,
      hentry a, Cslib.BitString.add_self, hD₀_zero, one_mul, hu_eq, ← mul_inv, ← sq,
      inv_pow, inv_eq_one, ← pow_mul] at ha
    simpa using ha
  rcases (mem_diagRootGroup_iff D₀).mp hD₀_8 with ⟨f, hf0, hD₀_eq⟩
  refine ⟨hP3, c, hc, f, hf0, ?_, hD₀_eq⟩
  -- For any `S` with `|S| ≥ 2`, pick `j ∈ S`, let `T = S.erase j` (nonempty).
  -- Since `pauliXUnitary (singleBit j) * D₀ * pauliXUnitary (singleBit j) * D₀⁻¹` is up to phase
  -- in `diagRootGroup n 2`, `derivBit j f` takes only even values in `ZMod 8`!
  intro S hS2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨j, hj⟩
  let T := S.erase j
  have hjT : j ∉ T := Finset.notMem_erase j S
  have hST : insert j T = S := Finset.insert_erase hj
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
  rcases hE_root2 (singleBit j) with ⟨u, hu, hmem2⟩
  rcases (mem_diagRootGroup_iff _).mp hmem2 with ⟨g, hg0, hgeq⟩
  have hderiv_even : ∀ x, derivBit j f x = -doubleLift 2 (g x) := by
    intro x
    have hEdiag : IsDiagonal (pauliXUnitary (singleBit j) * D₀ *
        pauliXUnitary (singleBit j) * D₀⁻¹) := by
      have h1 : pauliXUnitary (singleBit j) * D₀ * pauliXUnitary (singleBit j) =
          pauliXUnitary (singleBit j) * D₀ * (pauliXUnitary (singleBit j))⁻¹ := by
        rw [pauliXUnitary_inv]
      rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact (hD₀_diag.conj_perm _).mul hD₀_diag.inv
    have hentry : ∀ y, diagEntry (pauliXUnitary (singleBit j) * D₀ *
        pauliXUnitary (singleBit j) * D₀⁻¹) y =
        diagEntry D₀ (y + singleBit j) * (diagEntry D₀ y)⁻¹ := by
      intro y
      have h1 : pauliXUnitary (singleBit j) * D₀ * pauliXUnitary (singleBit j) =
          pauliXUnitary (singleBit j) * D₀ * (pauliXUnitary (singleBit j))⁻¹ := by
        rw [pauliXUnitary_inv]
      have h2 : IsDiagonal (pauliXUnitary (singleBit j) * D₀ * pauliXUnitary (singleBit j)) := by
        rw [h1, pauliXUnitary_eq_permUnitaryHom]; exact hD₀_diag.conj_perm _
      rw [h2.diagEntry_mul hD₀_diag.inv, h1, pauliXUnitary_eq_permUnitaryHom,
        diagEntry_conj_perm, hD₀_diag.diagEntry_inv]
      have hinv : (Equiv.addRight (singleBit j))⁻¹ y = y + singleBit j := by
        change Equiv.addRight (-singleBit j) y = y + singleBit j
        have hneg : (-singleBit j : Fin n → Bool) = singleBit j := by
          ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self (singleBit j)) ▸ rfl)
        simp [Equiv.addRight, hneg]
      rw [hinv]
    have h0' := congr_arg (fun U : QubitUnitary n => diagEntry U 0) hgeq
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hEdiag, diagEntry_phaseUnitary,
      hentry 0, zero_add, hD₀_zero, inv_one, mul_one, diagEntry_diagRootUnitary, hg0,
      zmodRoot_zero] at h0'
    have hu_eq : u = (diagEntry D₀ (singleBit j))⁻¹ := eq_inv_of_mul_eq_one_left h0'
    have hx' := congr_arg (fun U : QubitUnitary n => diagEntry U x) hgeq
    rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hEdiag, diagEntry_phaseUnitary,
      hentry x, hu_eq, diagEntry_diagRootUnitary, hD₀_eq, diagEntry_diagRootUnitary,
      diagEntry_diagRootUnitary, diagEntry_diagRootUnitary] at hx'
    apply zmodRoot_injective 3
    rw [zmodRoot_neg, zmodRoot_doubleLift, ← hx', derivBit_apply, zmodRoot_sub, zmodRoot_add]
    have h1 : zmodRoot 3 (f (singleBit j)) ≠ 0 := by
      intro hz; have h := zmodRoot_unit 3 (f (singleBit j)); rw [hz, mul_zero] at h
      exact zero_ne_one h
    have h2 : zmodRoot 3 (f x) ≠ 0 := by
      intro hz; have h := zmodRoot_unit 3 (f x); rw [hz, mul_zero] at h
      exact zero_ne_one h
    have h3 : zmodRoot 3 (f (x + singleBit j)) ≠ 0 := by
      intro hz; have h := zmodRoot_unit 3 (f (x + singleBit j)); rw [hz, mul_zero] at h
      exact zero_ne_one h
    field_simp [h1, h2, h3]
  have hmc : mobiusCoeff (derivBit j f) T = -doubleLift 2 (mobiusCoeff g T) := by
    have h1 : derivBit j f = fun x => -(doubleLift 2 (g x)) := funext hderiv_even
    rw [h1, show (fun x => -doubleLift 2 (g x)) = -(fun x => doubleLift 2 (g x)) from rfl,
      mobiusCoeff_neg, mobiusCoeff_map]
  have hneg := mobiusCoeff_derivBit_not_mem j f hjT hTne
  rw [hST, hmc] at hneg
  have heqS : mobiusCoeff f S = doubleLift 2 (mobiusCoeff g T) := by
    have := congr_arg Neg.neg hneg
    simpa using this.symm
  rw [heqS]
  exact (mem_range_doubleLift_iff 2 _).mp ⟨mobiusCoeff g T, rfl⟩

end Papers.arxiv_2507_14370
