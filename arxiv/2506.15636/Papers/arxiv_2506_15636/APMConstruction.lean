module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.ProtographTannerCycles

/-!
# APM Construction Criteria, Sequential Pruning Algorithm, and Table II Witness

Sections V.A–V.B (`main.tex:1489–1588`) of `arXiv:2506.15636`: dihedral block-cycle equivalence
(`BlockCycle.IsDihedrallyEquiv`), Guiding Properties 1 and 2 (`HasProtographGirthAtLeast2L`,
`HasUniqueMinBlockCyclesUTCBC`), APM Design Criteria (a)–(c) (`SatisfiesAPMCriteria`), Algorithm 1
partial-list acceptance (`AcceptsPartialAPMList`), and Table II $P = 384$ certification
(`tableII384F`, `tableII384G`, `satisfiesAPMCriteria_tableII384`, `egirth_tableII384_eq_twelve`).
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2506_15636
open scoped Matrix

/-! ### 1. Dihedral Block-Cycle Equivalence, Properties 1 & 2, Criteria (a)–(c), & Algorithm 1 -/

/-- Dihedral equivalence of block cycles (`main.tex:1494, 1545`): equal `2 * n`-block visitation
sequence up to cyclic shift or reversal. -/
def BlockCycle.IsDihedrallyEquiv {ρ κ : Type*} {n : ℕ} (B₁ B₂ : BlockCycle ρ κ n) : Prop :=
  ∃ δ : Fin (2 * n),
    (∀ s : Fin (2 * n), B₁.visitedBlock s =
      B₂.visitedBlock ⟨(s.val + δ.val) % (2 * n), Nat.mod_lt _ δ.pos⟩) ∨
    (∀ s : Fin (2 * n), B₁.visitedBlock s =
      B₂.visitedBlock ⟨(δ.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ δ.pos⟩)
@[grind =] theorem BlockCycle.isDihedrallyEquiv_iff {ρ κ : Type*} {n : ℕ}
    (B₁ B₂ : BlockCycle ρ κ n) : B₁.IsDihedrallyEquiv B₂ ↔ ∃ δ : Fin (2 * n),
      (∀ s : Fin (2 * n), B₁.visitedBlock s =
        B₂.visitedBlock ⟨(s.val + δ.val) % (2 * n), Nat.mod_lt _ δ.pos⟩) ∨
      (∀ s : Fin (2 * n), B₁.visitedBlock s =
        B₂.visitedBlock ⟨(δ.val + 2 * n - s.val) % (2 * n), Nat.mod_lt _ δ.pos⟩) := by rfl

/-- Reflexivity of `BlockCycle.IsDihedrallyEquiv`. -/
theorem BlockCycle.IsDihedrallyEquiv.refl {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n) :
    B.IsDihedrallyEquiv B :=
  ⟨⟨0, Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two B.two_le)⟩,
    Or.inl fun s ↦ congrArg B.visitedBlock (Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt]))⟩

/-- Symmetry of `BlockCycle.IsDihedrallyEquiv`. -/
theorem BlockCycle.IsDihedrallyEquiv.symm {ρ κ : Type*} {n : ℕ} {B₁ B₂ : BlockCycle ρ κ n}
    (h : B₁.IsDihedrallyEquiv B₂) : B₂.IsDihedrallyEquiv B₁ := by
  obtain ⟨δ, hfwd | hrev⟩ := h
  · refine ⟨⟨(2 * n - δ.val) % (2 * n), Nat.mod_lt _ δ.pos⟩, Or.inl fun t ↦
      (congrArg B₂.visitedBlock (Fin.ext ?_).symm).trans
        (hfwd ⟨(t.val + (2 * n - δ.val) % (2 * n)) % (2 * n), Nat.mod_lt _ δ.pos⟩).symm⟩
    dsimp; rw [Nat.mod_add_mod, show t.val + (2 * n - δ.val) % (2 * n) + δ.val =
      (2 * n - δ.val) % (2 * n) + (t.val + δ.val) by omega, Nat.mod_add_mod,
      show 2 * n - δ.val + (t.val + δ.val) = t.val + 2 * n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  · refine ⟨δ, Or.inr fun t ↦ (congrArg B₂.visitedBlock (Fin.ext ?_).symm).trans
      (hrev ⟨(δ.val + 2 * n - t.val) % (2 * n), Nat.mod_lt _ δ.pos⟩).symm⟩
    dsimp; rcases le_or_gt t.val δ.val with hle | hgt
    · rw [show δ.val + 2 * n - t.val = (δ.val - t.val) + 2 * n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : δ.val - t.val < 2 * n),
        show δ.val + 2 * n - (δ.val - t.val) = t.val + 2 * n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
    · rw [Nat.mod_eq_of_lt (by omega : δ.val + 2 * n - t.val < 2 * n),
        show δ.val + 2 * n - (δ.val + 2 * n - t.val) = t.val by omega, Nat.mod_eq_of_lt t.isLt]

/-- One-step cyclic shift `t ↦ B.nextIdx t` of a block cycle `B`. -/
def BlockCycle.shiftOne {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n) : BlockCycle ρ κ n where
  two_le := B.two_le
  rowIdx t := B.rowIdx (B.nextIdx t)
  colIdx t := B.colIdx (B.nextIdx t)
  col_step_ne t := by
    rw [show B.nextIdx ⟨(t.val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ =
      ⟨((B.nextIdx t).val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ from
        Fin.ext (by simp [Nat.add_mod])]; exact B.col_step_ne (B.nextIdx t)
  row_step_ne t := by
    rw [show B.nextIdx ⟨(t.val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ =
      ⟨((B.nextIdx t).val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ from
        Fin.ext (by simp [Nat.add_mod])]; exact B.row_step_ne (B.nextIdx t)
@[simp, grind =] theorem BlockCycle.shiftOne_rowIdx {ρ κ : Type*} {n : ℕ}
    (B : BlockCycle ρ κ n) (t : Fin n) : B.shiftOne.rowIdx t = B.rowIdx (B.nextIdx t) := by rfl
@[simp, grind =] theorem BlockCycle.shiftOne_colIdx {ρ κ : Type*} {n : ℕ}
    (B : BlockCycle ρ κ n) (t : Fin n) : B.shiftOne.colIdx t = B.colIdx (B.nextIdx t) := by rfl

private lemma prod_ofFn_snoc {M : Type*} [Monoid M] : ∀ (d : ℕ) (u : ℕ → M),
    (List.ofFn fun i : Fin (d + 1) ↦ u i.val).prod =
      (List.ofFn fun i : Fin d ↦ u i.val).prod * u d
  | 0, _ => by simp
  | d + 1, u => by
    rw [List.ofFn_succ, List.prod_cons, Fin.val_zero,
      show (List.ofFn fun i : Fin (d + 1) ↦ u i.succ.val) =
        List.ofFn fun i : Fin (d + 1) ↦ u (i.val + 1) from rfl,
      prod_ofFn_snoc d (fun k ↦ u (k + 1)), List.ofFn_succ, List.prod_cons, Fin.val_zero]
    simp only [Fin.val_succ, mul_assoc]
private lemma BlockCycle.IsClosed.shiftOne {ρ κ ι : Type*} {n : ℕ}
    {H : ρ → κ → Equiv.Perm ι} {B : BlockCycle ρ κ n} (hB : B.IsClosed H) :
    B.shiftOne.IsClosed H := by
  obtain ⟨x, hx⟩ := (B.isClosed_iff H).mp hB
  have hinv : (B.compositePerm H)⁻¹ x = x := by
    simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using hx.symm
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by have := B.two_le; omega⟩
  let g : Fin (d + 1) → Equiv.Perm ι := fun t ↦
    (H (B.rowIdx t) (B.colIdx t))⁻¹ * H (B.rowIdx t) (B.colIdx (B.nextIdx t))
  have hn1 : ∀ t : Fin (d + 1), B.shiftOne.nextIdx t = B.nextIdx t := fun _ ↦ Fin.ext (by simp)
  have hconj : (B.shiftOne.compositePerm H)⁻¹ = (g 0)⁻¹ * (B.compositePerm H)⁻¹ * g 0 := by
    rw [BlockCycle.inv_compositePerm, BlockCycle.inv_compositePerm,
      show (List.ofFn fun t : Fin (d + 1) ↦
          (H (B.shiftOne.rowIdx t) (B.shiftOne.colIdx t))⁻¹ *
            H (B.shiftOne.rowIdx t) (B.shiftOne.colIdx (B.shiftOne.nextIdx t))) =
        List.ofFn fun i : Fin (d + 1) ↦ g ⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ from
        congrArg List.ofFn (funext fun i ↦ by
          simp only [BlockCycle.shiftOne_rowIdx, BlockCycle.shiftOne_colIdx, hn1]
          exact congrArg g (B.nextIdx_def i)),
      prod_ofFn_snoc d (fun k ↦ g ⟨(k + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩),
      show (List.ofFn fun i : Fin d ↦ g ⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩) =
        List.ofFn fun i : Fin d ↦ g i.succ from
        congrArg List.ofFn (funext fun i ↦ congrArg g (Fin.ext (Nat.mod_eq_of_lt (by omega)))),
      show (⟨(d + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩ : Fin (d + 1)) = 0 from
        Fin.ext (Nat.mod_self _)]
    change _ = (g 0)⁻¹ * (List.ofFn g).prod * g 0; rw [List.ofFn_succ, List.prod_cons]; group
  rw [BlockCycle.isClosed_iff]; refine ⟨(g 0)⁻¹ x, ?_⟩
  have hfix : (B.shiftOne.compositePerm H)⁻¹ ((g 0)⁻¹ x) = (g 0)⁻¹ x := by
    rw [hconj]; simp [Equiv.Perm.mul_apply, hinv]
  simpa using (congrArg (B.shiftOne.compositePerm H) hfix).symm
private lemma BlockCycle.visitedBlock_shiftOne {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n)
    (s : Fin (2 * n)) : B.shiftOne.visitedBlock s = B.visitedBlock ⟨(s.val + 2) % (2 * n),
      Nat.mod_lt _ (Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two B.two_le))⟩ := by
  have hn2 : 2 ≤ n := B.two_le
  have hpar : ((s.val + 2) % (2 * n)) % 2 = s.val % 2 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]; omega
  have hdiv : (⟨((s.val + 2) % (2 * n)) / 2,
      Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩ : Fin n) =
      B.nextIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩ := by
    ext; simp only [BlockCycle.val_nextIdx]
    rcases lt_or_ge (s.val + 2) (2 * n) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : s.val / 2 + 1 < n)]; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : s.val + 2 - 2 * n < 2 * n),
        show s.val / 2 + 1 = n by omega, Nat.mod_self]; omega
  simp only [BlockCycle.visitedBlock_apply, hpar, hdiv, BlockCycle.shiftOne_rowIdx,
    BlockCycle.shiftOne_colIdx, show B.shiftOne.nextIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩ =
      B.nextIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩ from Fin.ext (by simp)]
private lemma BlockCycle.IsDihedrallyEquiv.of_shiftOne {ρ κ : Type*} {n : ℕ}
    {B B₀ : BlockCycle ρ κ n} (h : B.shiftOne.IsDihedrallyEquiv B₀) :
    B.IsDihedrallyEquiv B₀ := by
  have h2n : 4 ≤ 2 * n := by have := B.two_le; omega
  let u (s : Fin (2 * n)) : Fin (2 * n) := ⟨(s.val + 2 * n - 2) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hlhs (s : Fin (2 * n)) : B.shiftOne.visitedBlock (u s) = B.visitedBlock s := by
    rw [B.visitedBlock_shiftOne (u s)]; congr 1; ext; dsimp [u]
    rw [Nat.mod_add_mod, show s.val + 2 * n - 2 + 2 = s.val + 2 * n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
  obtain ⟨δ, hfwd | hrev⟩ := h
  · refine ⟨⟨(δ.val + 2 * n - 2) % (2 * n), Nat.mod_lt _ δ.pos⟩, Or.inl fun s ↦ ?_⟩
    rw [← hlhs s, hfwd (u s)]; congr 1; ext; dsimp [u]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  · refine ⟨⟨(δ.val + 2) % (2 * n), Nat.mod_lt _ δ.pos⟩, Or.inr fun s ↦ ?_⟩
    rw [← hlhs s, hrev (u s)]; congr 1; ext; dsimp [u]
    refine Eq.trans ?_ (Eq.symm ?_) (b := (δ.val + 2 + 2 * n - s.val) % (2 * n))
    · rcases le_or_gt 2 s.val with hs2 | hs2
      · rw [show s.val + 2 * n - 2 = (s.val - 2) + 2 * n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : s.val - 2 < 2 * n),
          show δ.val + 2 * n - (s.val - 2) = δ.val + 2 + 2 * n - s.val by omega]
      · rw [Nat.mod_eq_of_lt (by omega : s.val + 2 * n - 2 < 2 * n),
          show δ.val + 2 * n - (s.val + 2 * n - 2) = δ.val + 2 - s.val by omega,
          show δ.val + 2 + 2 * n - s.val = (δ.val + 2 - s.val) + 2 * n by omega, Nat.add_mod_right]
    · rcases lt_or_ge (δ.val + 2) (2 * n) with hδ | hδ
      · rw [Nat.mod_eq_of_lt hδ]
      · rw [Nat.mod_eq_sub_mod hδ, Nat.mod_eq_of_lt (by omega : δ.val + 2 - 2 * n < 2 * n),
          show δ.val + 2 - 2 * n + 2 * n - s.val = δ.val + 2 - s.val by omega,
          show δ.val + 2 + 2 * n - s.val = (δ.val + 2 - s.val) + 2 * n by omega, Nat.add_mod_right]

/-- **Property 1 (`\label{000948_6Jun25}`, `main.tex:1493`)**: both $\hat{H}_X$ and $\hat{H}_Z$ have
extended Tanner girth at least $2L = 4m$. -/
def HasProtographGirthAtLeast2L {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) : Prop :=
  (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth ∧
    (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth
@[grind =] theorem hasProtographGirthAtLeast2L_iff {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) : HasProtographGirthAtLeast2L f g ↔
      (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth ∧
        (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth := by rfl

/-- **Property 2 (`\label{000952_6Jun25}`, `main.tex:1494`)**: every closed block cycle of length
$\le 4m$ in $\hat{H}_X$ or $\hat{H}_Z$ has length $4m$ (`n = 2 * m`) and is dihedrally equivalent to
an unavoidable TCBC $\underline{u}(k)$. -/
def HasUniqueMinBlockCyclesUTCBC {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : Prop :=
  ∀ n : ℕ, 2 * n ≤ 4 * m →
    (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n, B.IsClosed (protographPermArrayX 2 f g) →
      ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleX hm k)) ∧
    (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n, B.IsClosed (protographPermArrayZ 2 f g) →
      ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleZ hm k))
@[grind =] theorem hasUniqueMinBlockCyclesUTCBC_iff {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : HasUniqueMinBlockCyclesUTCBC hm f g ↔
      ∀ n : ℕ, 2 * n ≤ 4 * m →
        (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n, B.IsClosed (protographPermArrayX 2 f g) →
          ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleX hm k)) ∧
        (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n, B.IsClosed (protographPermArrayZ 2 f g) →
          ∃ (hn : n = 2 * m) (k : ZMod m),
            (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleZ hm k)) := by rfl

/-- Property 2 implies Property 1 (`main.tex:1493–1494`). -/
theorem HasUniqueMinBlockCyclesUTCBC.hasProtographGirthAtLeast2L {m P : ℕ} {hm : 2 ≤ m}
    {f g : ZMod m → Equiv.Perm (ZMod P)} (huniq : HasUniqueMinBlockCyclesUTCBC hm f g) :
    HasProtographGirthAtLeast2L f g := by
  refine ⟨?_, ?_⟩ <;> rw [egirth_tannerGraph_expandPermArray] <;>
    refine le_iInf fun n ↦ le_iInf fun B ↦ le_iInf fun hB ↦ ?_
  · rcases le_or_gt (2 * n) (4 * m) with hle | hgt
    · obtain ⟨rfl, _⟩ := (huniq n hle).1 B hB; exact_mod_cast (show 4 * m ≤ 2 * (2 * m) by omega)
    · exact_mod_cast hgt.le
  · rcases le_or_gt (2 * n) (4 * m) with hle | hgt
    · obtain ⟨rfl, _⟩ := (huniq n hle).2 B hB; exact_mod_cast (show 4 * m ≤ 2 * (2 * m) by omega)
    · exact_mod_cast hgt.le

/-- **APM Design Criteria (a)–(c) (`main.tex:1536–1550`)**: affine permutations satisfying
Requirement 1, intra-sequence non-commutativity, and unique minimal closed block cycles (UTCBCs). -/
structure SatisfiesAPMCriteria {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : Prop where
  /-- Every entry of `f` and `g` lies in `affinePermSubgroup P`. -/
  mem_affine : ∀ i : ZMod m, f i ∈ affinePermSubgroup P ∧ g i ∈ affinePermSubgroup P
  /-- Criterion (a): `(f, g)` satisfies Requirement 1 (`IsOrthogonalProtographPair 2 f g`). -/
  orthogonal : IsOrthogonalProtographPair 2 f g
  /-- Criterion (b) for `f`: not all `f i` commute pairwise. -/
  noncomm_f : ∃ i j : ZMod m, ¬ Commute (f i) (f j)
  /-- Criterion (b) for `g`: not all `g i` commute pairwise. -/
  noncomm_g : ∃ i j : ZMod m, ¬ Commute (g i) (g j)
  /-- Criterion (c): closed block cycles of length $\le 4m$ in $\hat{H}_X, \hat{H}_Z$ are UTCBCs. -/
  unique_min_cycles : HasUniqueMinBlockCyclesUTCBC hm f g

/-- For $2 \le m$, `SatisfiesAPMCriteria hm f g` implies exact extended Tanner girth $4m = 2L$ for
both $\hat{H}_X$ and $\hat{H}_Z$. -/
theorem SatisfiesAPMCriteria.egirth_eq_four_mul {m P : ℕ} {hm : 2 ≤ m}
    {f g : ZMod m → Equiv.Perm (ZMod P)} (hcrit : SatisfiesAPMCriteria hm f g) :
    (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth = 4 * m ∧
      (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth = 4 * m := by
  obtain ⟨hgX, hgZ⟩ := hcrit.unique_min_cycles.hasProtographGirthAtLeast2L
  obtain ⟨htcX, htcZ⟩ := isTotallyClosed_utcbcBlockCycleX_zero hm f g hcrit.orthogonal
  have h22 : (2 * (2 * m) : ℕ∞) = 4 * m := by exact_mod_cast (by ring : 2 * (2 * m) = 4 * m)
  exact ⟨le_antisymm (h22 ▸ htcX.isClosed.egirth_le) hgX,
    le_antisymm (h22 ▸ htcZ.isClosed.egirth_le) hgZ⟩

/-- For $m = 3$ ($L = 6$), `SatisfiesAPMCriteria` implies exact Tanner girth $12$ for
$\hat{H}_X, \hat{H}_Z$ and distinct UTCBC check rows (`main.tex:1549`). -/
theorem SatisfiesAPMCriteria.egirth_eq_twelve_and_distinctRows {P : ℕ}
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} (hcrit : SatisfiesAPMCriteria (by decide) f g) :
    (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth = 12 ∧
      (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth = 12 ∧
      ∀ k : ZMod 3, HasDistinctUTCBCRows f g k ∧ HasDistinctUTCBCRowsZ f g k := by
  obtain ⟨hgX, hgZ⟩ := hcrit.unique_min_cycles.hasProtographGirthAtLeast2L
  obtain ⟨heX, heZ⟩ := hcrit.egirth_eq_four_mul
  have h12 : (4 * (3 : ℕ) : ℕ∞) = 12 := by norm_num
  have hall := (isOrthogonalProtographPair_two_three_iff f g).mp hcrit.orthogonal
  exact ⟨heX.trans h12, heZ.trans h12,
    fun k ↦ ⟨hasDistinctUTCBCRows_of_egirth_ge (by decide) f g k (fun _ ↦ ⟨hall _ _, hall _ _⟩) hgZ,
      hasDistinctUTCBCRowsZ_of_egirth_ge (by decide) f g k (fun _ ↦ ⟨hall _ _, hall _ _⟩) hgX⟩⟩

/-- Interleaved column prefix `{f_0, g_0, f_1, g_1, ...}` at step `t` (`main.tex:1560–1585`). -/
def apmInterleaveCols (m t : ℕ) : Set (ZMod m ⊕ ZMod m) :=
  {c | match c with | Sum.inl i => 2 * i.val < t | Sum.inr i => 2 * i.val + 1 < t}
theorem apmInterleaveCols_def (m t : ℕ) : apmInterleaveCols m t =
    {c | match c with | Sum.inl i => 2 * i.val < t | Sum.inr i => 2 * i.val + 1 < t} := by rfl
@[simp, grind =] theorem mem_apmInterleaveCols_inl_iff {m t : ℕ} (i : ZMod m) :
    Sum.inl i ∈ apmInterleaveCols m t ↔ 2 * i.val < t := by rfl
@[simp, grind =] theorem mem_apmInterleaveCols_inr_iff {m t : ℕ} (i : ZMod m) :
    Sum.inr i ∈ apmInterleaveCols m t ↔ 2 * i.val + 1 < t := by rfl

/-- Block `(r₀, c)` of $\hat{H}_X$ is populated at step `t` (`main.tex:1560–1585`). -/
def apmPopulatedX (m t : ℕ) (r₀ : Fin 2) : ZMod m ⊕ ZMod m → Prop
  | .inl ℓ => .inl (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t
  | .inr ℓ => .inr (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t
@[grind =] theorem apmPopulatedX_iff (m t : ℕ) (r₀ : Fin 2) (c : ZMod m ⊕ ZMod m) :
    apmPopulatedX m t r₀ c ↔ match c with
      | .inl ℓ => .inl (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t
      | .inr ℓ => .inr (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t := by rfl
@[simp, grind =] theorem apmPopulatedX_inl (m t : ℕ) (r₀ : Fin 2) (ℓ : ZMod m) :
    apmPopulatedX m t r₀ (.inl ℓ) ↔ .inl (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t := by rfl
@[simp, grind =] theorem apmPopulatedX_inr (m t : ℕ) (r₀ : Fin 2) (ℓ : ZMod m) :
    apmPopulatedX m t r₀ (.inr ℓ) ↔ .inr (ℓ - (r₀.val : ZMod m)) ∈ apmInterleaveCols m t := by rfl

/-- Block `(r₀, c)` of $\hat{H}_Z$ is populated at step `t` (`main.tex:1560–1585`). -/
def apmPopulatedZ (m t : ℕ) (r₀ : Fin 2) : ZMod m ⊕ ZMod m → Prop
  | .inl ℓ => .inr (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t
  | .inr ℓ => .inl (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t
@[grind =] theorem apmPopulatedZ_iff (m t : ℕ) (r₀ : Fin 2) (c : ZMod m ⊕ ZMod m) :
    apmPopulatedZ m t r₀ c ↔ match c with
      | .inl ℓ => .inr (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t
      | .inr ℓ => .inl (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t := by rfl
@[simp, grind =] theorem apmPopulatedZ_inl (m t : ℕ) (r₀ : Fin 2) (ℓ : ZMod m) :
    apmPopulatedZ m t r₀ (.inl ℓ) ↔
      .inr (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t := by rfl
@[simp, grind =] theorem apmPopulatedZ_inr (m t : ℕ) (r₀ : Fin 2) (ℓ : ZMod m) :
    apmPopulatedZ m t r₀ (.inr ℓ) ↔
      .inl (-(ℓ - (r₀.val : ZMod m))) ∈ apmInterleaveCols m t := by rfl

/-- **Algorithm 1 Partial-List Acceptance Predicate (`\label{alg:fg_construction}`,
`main.tex:1560–1585`)**: candidate `(f, g)` populated up to prefix `t` satisfies affine membership,
Requirement 1 on populated pairs, intra-sequence non-commutativity once `f` or `g` is complete, and
Criterion (c) on populated block cycles of length $\le 4m$. -/
def AcceptsPartialAPMList {m P : ℕ} (hm : 2 ≤ m) (t : ℕ)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : Prop :=
  (∀ i, (Sum.inl i ∈ apmInterleaveCols m t → f i ∈ affinePermSubgroup P) ∧
    (Sum.inr i ∈ apmInterleaveCols m t → g i ∈ affinePermSubgroup P)) ∧
  (∀ (ℓ : ZMod m) (j k : Fin 2), Sum.inr (ℓ - (j.val : ZMod m)) ∈ apmInterleaveCols m t →
    Sum.inl ((k.val : ZMod m) - ℓ) ∈ apmInterleaveCols m t →
      Commute (g (ℓ - (j.val : ZMod m))) (f ((k.val : ZMod m) - ℓ))) ∧
  (((∀ i, Sum.inl i ∈ apmInterleaveCols m t) → ∃ i j : ZMod m, ¬ Commute (f i) (f j)) ∧
    ((∀ i, Sum.inr i ∈ apmInterleaveCols m t) → ∃ i j : ZMod m, ¬ Commute (g i) (g j))) ∧
  ∀ n : ℕ, 2 * n ≤ 4 * m →
    (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n,
      (∀ s, apmPopulatedX m t (B.visitedBlock s).1 (B.visitedBlock s).2) →
      B.IsClosed (protographPermArrayX 2 f g) →
        ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleX hm k)) ∧
    (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n,
      (∀ s, apmPopulatedZ m t (B.visitedBlock s).1 (B.visitedBlock s).2) →
      B.IsClosed (protographPermArrayZ 2 f g) →
        ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleZ hm k))
@[grind =] theorem acceptsPartialAPMList_iff {m P : ℕ} (hm : 2 ≤ m) (t : ℕ)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : AcceptsPartialAPMList hm t f g ↔
      (∀ i, (Sum.inl i ∈ apmInterleaveCols m t → f i ∈ affinePermSubgroup P) ∧
        (Sum.inr i ∈ apmInterleaveCols m t → g i ∈ affinePermSubgroup P)) ∧
      (∀ (ℓ : ZMod m) (j k : Fin 2), Sum.inr (ℓ - (j.val : ZMod m)) ∈ apmInterleaveCols m t →
        Sum.inl ((k.val : ZMod m) - ℓ) ∈ apmInterleaveCols m t →
          Commute (g (ℓ - (j.val : ZMod m))) (f ((k.val : ZMod m) - ℓ))) ∧
      (((∀ i, Sum.inl i ∈ apmInterleaveCols m t) → ∃ i j : ZMod m, ¬ Commute (f i) (f j)) ∧
        ((∀ i, Sum.inr i ∈ apmInterleaveCols m t) → ∃ i j : ZMod m, ¬ Commute (g i) (g j))) ∧
      ∀ n : ℕ, 2 * n ≤ 4 * m →
        (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n,
          (∀ s, apmPopulatedX m t (B.visitedBlock s).1 (B.visitedBlock s).2) →
          B.IsClosed (protographPermArrayX 2 f g) →
            ∃ (hn : n = 2 * m) (k : ZMod m), (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleX hm k)) ∧
        (∀ B : BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) n,
          (∀ s, apmPopulatedZ m t (B.visitedBlock s).1 (B.visitedBlock s).2) →
          B.IsClosed (protographPermArrayZ 2 f g) →
            ∃ (hn : n = 2 * m) (k : ZMod m),
              (hn ▸ B).IsDihedrallyEquiv (utcbcBlockCycleZ hm k)) := by rfl

private lemma isClosed_eq_of_visitedBlock_eq {ρ κ ι : Type*} {n : ℕ}
    {H₁ H₂ : ρ → κ → Equiv.Perm ι} (B : BlockCycle ρ κ n)
    (heq : ∀ s : Fin (2 * n), H₁ (B.visitedBlock s).1 (B.visitedBlock s).2 =
      H₂ (B.visitedBlock s).1 (B.visitedBlock s).2) : B.IsClosed H₁ ↔ B.IsClosed H₂ := by
  have hcomp : B.compositePerm H₁ = B.compositePerm H₂ := by
    rw [BlockCycle.compositePerm_def, BlockCycle.compositePerm_def]
    refine congrArg List.prod (congrArg List.reverse (congrArg List.ofFn (funext fun u ↦ ?_)))
    have h0 := heq ⟨2 * u.val, by omega⟩; have h1 := heq ⟨2 * u.val + 1, by omega⟩
    simp only [BlockCycle.visitedBlock_apply, show (2 * u.val) % 2 = 0 by omega,
      show (2 * u.val) / 2 = u.val by omega, show (2 * u.val + 1) % 2 = 1 by omega,
      show (2 * u.val + 1) / 2 = u.val by omega, ↓reduceIte, one_ne_zero] at h0 h1
    rw [BlockCycle.stepPerm_def, BlockCycle.stepPerm_def, h0, h1]
  simp [BlockCycle.isClosed_iff, hcomp]

/-- Algorithm 1 prefix locality (`main.tex:1560–1585`): `AcceptsPartialAPMList hm t f g` depends
only on entries populated in `apmInterleaveCols m t`. -/
theorem acceptsPartialAPMList_congr {m P : ℕ} (hm : 2 ≤ m) (t : ℕ)
    {f₁ g₁ f₂ g₂ : ZMod m → Equiv.Perm (ZMod P)}
    (hf : ∀ i : ZMod m, Sum.inl i ∈ apmInterleaveCols m t → f₁ i = f₂ i)
    (hg : ∀ i : ZMod m, Sum.inr i ∈ apmInterleaveCols m t → g₁ i = g₂ i) :
    AcceptsPartialAPMList hm t f₁ g₁ ↔ AcceptsPartialAPMList hm t f₂ g₂ := by
  have hstep {f' g' f'' g'' : ZMod m → Equiv.Perm (ZMod P)}
      (hf' : ∀ i, Sum.inl i ∈ apmInterleaveCols m t → f' i = f'' i)
      (hg' : ∀ i, Sum.inr i ∈ apmInterleaveCols m t → g' i = g'' i) :
      AcceptsPartialAPMList hm t f' g' → AcceptsPartialAPMList hm t f'' g'' :=
    fun ⟨haff, horth, ⟨hncf, hncg⟩, hcyc⟩ ↦
      ⟨fun i ↦ ⟨fun hi ↦ hf' i hi ▸ (haff i).1 hi, fun hi ↦ hg' i hi ▸ (haff i).2 hi⟩,
       fun ℓ j k h1 h2 ↦ hg' _ h1 ▸ hf' _ h2 ▸ horth ℓ j k h1 h2,
       ⟨fun hall ↦ let ⟨i, j, hij⟩ := hncf hall; ⟨i, j, hf' i (hall i) ▸ hf' j (hall j) ▸ hij⟩,
        fun hall ↦ let ⟨i, j, hij⟩ := hncg hall; ⟨i, j, hg' i (hall i) ▸ hg' j (hall j) ▸ hij⟩⟩,
       fun n hn ↦
        ⟨fun B hpop hB ↦ (hcyc n hn).1 B hpop <|
          (isClosed_eq_of_visitedBlock_eq B fun s ↦ by
            have hs := hpop s; generalize B.visitedBlock s = vb at hs ⊢; rcases vb with ⟨r₀, ℓ | ℓ⟩
            · dsimp only at hs ⊢; simpa [protographPermArrayX_inl] using hf' _ hs
            · dsimp only at hs ⊢; simpa [protographPermArrayX_inr] using hg' _ hs).mpr hB,
         fun B hpop hB ↦ (hcyc n hn).2 B hpop <|
          (isClosed_eq_of_visitedBlock_eq B fun s ↦ by
            have hs := hpop s; generalize B.visitedBlock s = vb at hs ⊢; rcases vb with ⟨r₀, ℓ | ℓ⟩
            · dsimp only at hs ⊢; simpa [protographPermArrayZ_inl] using congrArg Inv.inv (hg' _ hs)
            · dsimp only at hs ⊢
              simpa [protographPermArrayZ_inr] using congrArg Inv.inv (hf' _ hs)).mpr hB⟩⟩
  exact ⟨hstep hf hg, hstep (fun i hi ↦ (hf i hi).symm) (fun i hi ↦ (hg i hi).symm)⟩

/-- Soundness and completeness of Algorithm 1 (`main.tex:1560–1585`): at full length `t = 2 * m`,
`AcceptsPartialAPMList` is equivalent to `SatisfiesAPMCriteria`, and every `SatisfiesAPMCriteria`
pair passes all intermediate pruning stages `t ≤ 2 * m`. -/
theorem acceptsPartialAPMList_full_iff_satisfiesAPMCriteria {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) :
    (AcceptsPartialAPMList hm (2 * m) f g ↔ SatisfiesAPMCriteria hm f g) ∧
      (SatisfiesAPMCriteria hm f g → ∀ t ≤ 2 * m, AcceptsPartialAPMList hm t f g) := by
  have : NeZero m := ⟨by omega⟩
  have huniv : ∀ c : ZMod m ⊕ ZMod m, c ∈ apmInterleaveCols m (2 * m) := by
    rintro (i | i) <;> (have := i.val_lt; simp only [mem_apmInterleaveCols_inl_iff,
      mem_apmInterleaveCols_inr_iff]; omega)
  have hmono : SatisfiesAPMCriteria hm f g → ∀ t, AcceptsPartialAPMList hm t f g := fun hcrit t ↦
    ⟨fun i ↦ ⟨fun _ ↦ (hcrit.mem_affine i).1, fun _ ↦ (hcrit.mem_affine i).2⟩,
      fun ℓ j k _ _ ↦ (isOrthogonalProtographPair_iff 2 f g).mp hcrit.orthogonal ℓ j k,
      ⟨fun _ ↦ hcrit.noncomm_f, fun _ ↦ hcrit.noncomm_g⟩,
      fun n hn ↦ ⟨fun B _ hB ↦ (hcrit.unique_min_cycles n hn).1 B hB,
        fun B _ hB ↦ (hcrit.unique_min_cycles n hn).2 B hB⟩⟩
  refine ⟨⟨fun ⟨haff, horth, ⟨hncf, hncg⟩, hcyc⟩ ↦ ?_, fun hcrit ↦ hmono hcrit (2 * m)⟩,
    fun hcrit t _ ↦ hmono hcrit t⟩
  exact ⟨fun i ↦ ⟨(haff i).1 (huniv _), (haff i).2 (huniv _)⟩,
    (isOrthogonalProtographPair_iff 2 f g).mpr fun ℓ j k ↦ horth ℓ j k (huniv _) (huniv _),
    hncf fun _ ↦ huniv _, hncg fun _ ↦ huniv _,
    fun n hn ↦
      ⟨fun B hB ↦ (hcyc n hn).1 B (fun s ↦ by rcases (B.visitedBlock s).2 <;> exact huniv _) hB,
       fun B hB ↦ (hcyc n hn).2 B (fun s ↦ by rcases (B.visitedBlock s).2 <;> exact huniv _) hB⟩⟩

/-! ### 2. Table II $P = 384$ Witness -/

/-- Table II $P = 384$ left APM sequence $\underline{f} = (221X+358, 101X+314, 217X+92)$
(`\label{tab:015542_17Apr25}`, `main.tex:1524`). -/
def tableII384F (k : ZMod 3) : Equiv.Perm (ZMod 384) :=
  if k = 0 then affinePerm ⟨221, 245, rfl, rfl⟩ 358
  else if k = 1 then affinePerm ⟨101, 365, rfl, rfl⟩ 314 else affinePerm ⟨217, 361, rfl, rfl⟩ 92

/-- Table II $P = 384$ right APM sequence $\underline{g} = (199X+303, 169X+324, 343X+375)$
(`\label{tab:015542_17Apr25}`, `main.tex:1524`). -/
def tableII384G (k : ZMod 3) : Equiv.Perm (ZMod 384) :=
  if k = 0 then affinePerm ⟨199, 247, rfl, rfl⟩ 303
  else if k = 1 then affinePerm ⟨169, 25, rfl, rfl⟩ 324 else affinePerm ⟨343, 103, rfl, rfl⟩ 375

@[simp, grind =] theorem tableII384F_apply (k : ZMod 3) (x : ZMod 384) : tableII384F k x =
    if k = 0 then 221 * x + 358 else if k = 1 then 101 * x + 314 else 217 * x + 92 := by
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [tableII384F, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1), affinePerm_apply]
@[simp, grind =] theorem tableII384F_inv_apply (k : ZMod 3) (x : ZMod 384) : (tableII384F k)⁻¹ x =
    if k = 0 then 245 * x + 226 else if k = 1 then 365 * x + 206 else 361 * x + 196 := by
  symm; rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, tableII384F_apply]
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 1)]
  · exact (by ring : _ = (221 * 245) * x + (221 * 226 + 358)).trans (by change 1 * x + 0 = x; ring)
  · exact (by ring : _ = (101 * 365) * x + (101 * 206 + 314)).trans (by change 1 * x + 0 = x; ring)
  · exact (by ring : _ = (217 * 361) * x + (217 * 196 + 92)).trans (by change 1 * x + 0 = x; ring)
@[simp, grind =] theorem tableII384G_apply (k : ZMod 3) (x : ZMod 384) : tableII384G k x =
    if k = 0 then 199 * x + 303 else if k = 1 then 169 * x + 324 else 343 * x + 375 := by
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [tableII384G, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1), affinePerm_apply]
@[simp, grind =] theorem tableII384G_inv_apply (k : ZMod 3) (x : ZMod 384) : (tableII384G k)⁻¹ x =
    if k = 0 then 247 * x + 39 else if k = 1 then 25 * x + 348 else 103 * x + 159 := by
  symm; rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, tableII384G_apply]
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 1)]
  · exact (by ring : _ = (199 * 247) * x + (199 * 39 + 303)).trans (by change 1 * x + 0 = x; ring)
  · exact (by ring : _ = (169 * 25) * x + (169 * 348 + 324)).trans (by change 1 * x + 0 = x; ring)
  · exact (by ring : _ = (343 * 103) * x + (343 * 159 + 375)).trans (by change 1 * x + 0 = x; ring)

private def encodeCol3 : ZMod 3 ⊕ ZMod 3 → ℕ | .inl i => i.val | .inr i => 3 + i.val
private def decodeCol3 : ℕ → ZMod 3 ⊕ ZMod 3
  | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1 | _ => .inr 2
private lemma encodeCol3_lt (c : ZMod 3 ⊕ ZMod 3) : encodeCol3 c < 6 := by revert c; decide
private lemma encodeCol3_injective : Function.Injective encodeCol3 := by decide
private lemma decodeCol3_encodeCol3 (c : ZMod 3 ⊕ ZMod 3) : decodeCol3 (encodeCol3 c) = c := by
  revert c; decide
private def affComp384 (p₁ p₂ : ℕ × ℕ) : ℕ × ℕ :=
  ((p₁.1 * p₂.1) % 384, (p₁.1 * p₂.2 + p₁.2) % 384)
private lemma affComp384_assoc (p₁ p₂ p₃ : ℕ × ℕ) :
    affComp384 (affComp384 p₁ p₂) p₃ = affComp384 p₁ (affComp384 p₂ p₃) := by
  have eq_of_zmod {a b : ℕ} (ha : a < 384) (hb : b < 384)
      (h : (a : ZMod 384) = (b : ZMod 384)) : a = b := by
    simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h
  refine Prod.ext (eq_of_zmod (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_)
    (eq_of_zmod (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_) <;>
    (simp only [affComp384, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]; ring)
private lemma affComp384_eval {π₁ π₂ : Equiv.Perm (ZMod 384)} {p₁ p₂ : ℕ × ℕ}
    (h₁ : ∀ x : ZMod 384, π₁ x = (p₁.1 : ZMod 384) * x + (p₁.2 : ZMod 384))
    (h₂ : ∀ x : ZMod 384, π₂ x = (p₂.1 : ZMod 384) * x + (p₂.2 : ZMod 384)) (x : ZMod 384) :
    (π₁ * π₂) x = ((affComp384 p₁ p₂).1 : ZMod 384) * x + ((affComp384 p₁ p₂).2 : ZMod 384) := by
  simp only [Equiv.Perm.mul_apply, h₁, h₂, affComp384, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
  ring
private def hasFP384 (p : ℕ × ℕ) : Bool :=
  ((384 - p.2 % 384) % 384) % Nat.gcd ((p.1 + 383) % 384) 384 == 0
private lemma no_fixed_point_of_hasFP384_false {p : ℕ × ℕ} (hfp : hasFP384 p = false)
    (x : ZMod 384) : (p.1 : ZMod 384) * x + (p.2 : ZMod 384) ≠ x := by
  intro hx; let c : ZMod 384 := (p.1 : ZMod 384) - 1; let w : ZMod 384 := -(p.2 : ZMod 384)
  have hcast : ((c.val * x.val : ℕ) : ZMod 384) = (w.val : ZMod 384) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; dsimp [c, w]; linear_combination hx
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ 384).mp hcast).of_dvd (Nat.gcd_dvd_right c.val 384)
  rw [Nat.ModEq] at hmod
  have hdvd : Nat.gcd c.val 384 ∣ w.val := Nat.dvd_of_mod_eq_zero
    (hmod.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)))
  have hcval : c.val = (p.1 + 383) % 384 := by
    rw [show c = ((p.1 + 383 : ℕ) : ZMod 384) by
      dsimp [c]; push_cast; rw [show (383 : ZMod 384) = -1 by decide]; ring, ZMod.val_natCast]
  have hwval : w.val = (384 - p.2 % 384) % 384 := by
    rw [show w = ((384 - p.2 % 384 : ℕ) : ZMod 384) by
      dsimp [w]; rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ (by decide))),
        ZMod.natCast_self, zero_sub, ZMod.natCast_mod], ZMod.val_natCast]
  rw [hcval, hwval] at hdvd
  have hbeq : hasFP384 p = true := by simp [hasFP384, Nat.mod_eq_zero_of_dvd hdvd]
  rw [hfp] at hbeq; cases hbeq
private def isUTCBC6Nat (c0 c1 c2 c3 c4 c5 : ℕ) : Bool :=
  (c0 == 0 && c2 == 1 && c4 == 2 && ((c1 == 3 && c3 == 5 && c5 == 4) ||
    (c1 == 4 && c3 == 3 && c5 == 5) || (c1 == 5 && c3 == 4 && c5 == 3))) ||
  (c0 == 3 && c2 == 4 && c4 == 5 && ((c1 == 0 && c3 == 2 && c5 == 1) ||
    (c1 == 1 && c3 == 0 && c5 == 2) || (c1 == 2 && c3 == 1 && c5 == 0)))
private def checkAll384 (h0 h0i h1 h1i : ℕ → ℕ × ℕ) : Bool :=
  let s0 cFrom cTo := affComp384 (h0i cFrom) (h0 cTo)
  let s1 cFrom cTo := affComp384 (h1i cFrom) (h1 cTo)
  (List.range 6).all (fun c0 ↦ (List.range 6).all (fun c1 ↦
    c0 == c1 || !hasFP384 (affComp384 (s0 c0 c1) (s1 c1 c0)))) &&
  (List.range 6).all (fun c0 ↦ (List.range 6).all (fun c1 ↦ c1 == c0 ||
    let p1 := s0 c0 c1
    (List.range 6).all (fun c2 ↦ c2 < c0 || c2 == c1 ||
      let p2 := affComp384 p1 (s1 c1 c2)
      (List.range 6).all (fun c3 ↦ c3 == c2 || c3 == c0 ||
        !hasFP384 (affComp384 p2 (affComp384 (s0 c2 c3) (s1 c3 c0))))))) &&
  (List.range 6).all (fun c0 ↦ (List.range 6).all (fun c1 ↦ c1 == c0 ||
    let p1 := s0 c0 c1
    (List.range 6).all (fun c2 ↦ c2 < c0 || c2 == c1 ||
      let p2 := affComp384 p1 (s1 c1 c2)
      (List.range 6).all (fun c3 ↦ c3 == c2 ||
        let p3 := affComp384 p2 (s0 c2 c3)
        (List.range 6).all (fun c4 ↦ c4 < c0 || c4 == c3 ||
          let p4 := affComp384 p3 (s1 c3 c4)
          (List.range 6).all (fun c5 ↦ c5 == c4 || c5 == c0 || isUTCBC6Nat c0 c1 c2 c3 c4 c5 ||
            !hasFP384 (affComp384 p4 (affComp384 (s0 c4 c5) (s1 c5 c0)))))))))

private lemma rowIdx_eq_mod_two_of_zero {κ : Type*} {d : ℕ} (hd : 1 ≤ d)
    (B : BlockCycle (Fin 2) κ (2 * d)) (h0 : B.rowIdx ⟨0, by omega⟩ = 0) :
    B = twoRowBlockCycle hd B.colIdx B.col_step_ne := by
  have hrow : ∀ k : ℕ, (hk : k < 2 * d) → B.rowIdx ⟨k, hk⟩ = ⟨k % 2, Nat.mod_lt _ Nat.two_pos⟩ := by
    intro k; induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk; have hne := B.row_step_ne ⟨k, by omega⟩
      rw [show (⟨(k + 1) % (2 * d), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d)) = ⟨k + 1, hk⟩ from
        Fin.ext (Nat.mod_eq_of_lt hk), ih (by omega)] at hne
      generalize B.rowIdx ⟨k + 1, hk⟩ = r at hne
      fin_cases r <;> rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2 <;>
        simp_all [show (k + 1) % 2 = 1 - k % 2 by omega]
  ext t
  · rw [twoRowBlockCycle_rowIdx]; exact congrArg Fin.val (hrow t.val t.isLt)
  · rw [twoRowBlockCycle_colIdx]
private lemma shiftOne_rowIdx_zero_eq {κ : Type*} {m : ℕ} (B : BlockCycle (Fin 2) κ m) :
    (B.shiftOne.rowIdx ⟨0, by have := B.two_le; omega⟩).val =
      1 - (B.rowIdx ⟨0, by have := B.two_le; omega⟩).val := by
  set z : Fin m := ⟨0, by have := B.two_le; omega⟩; have hm : 2 ≤ m := B.two_le
  have hne : (B.shiftOne.rowIdx z).val ≠ (B.rowIdx z).val := fun h ↦ by
    have hstep := B.row_step_ne z
    rw [show (⟨(z.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = B.nextIdx z from
      (B.nextIdx_def z).symm] at hstep; exact hstep (Fin.ext h)
  have h1 := (B.shiftOne.rowIdx z).isLt; have h2 := (B.rowIdx z).isLt; omega
private lemma shiftOne_shiftOne_rowIdx_zero {κ : Type*} {m : ℕ} (B : BlockCycle (Fin 2) κ m)
    (h0 : B.rowIdx ⟨0, by have := B.two_le; omega⟩ = 0) :
    B.shiftOne.shiftOne.rowIdx ⟨0, by have := B.two_le; omega⟩ = 0 :=
  Fin.ext (by rw [shiftOne_rowIdx_zero_eq, shiftOne_rowIdx_zero_eq, h0]; rfl)
private lemma shift2_col6 (B : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) 6) :
    B.shiftOne.shiftOne.colIdx 0 = B.colIdx 2 ∧ B.shiftOne.shiftOne.colIdx 2 = B.colIdx 4 ∧
      B.shiftOne.shiftOne.colIdx 4 = B.colIdx 0 :=
  ⟨congrArg B.colIdx (Fin.ext (by simp)), congrArg B.colIdx (Fin.ext (by simp)),
   congrArg B.colIdx (Fin.ext (by simp))⟩
private lemma exists_fixed_twoRow_of_isClosed {κ ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    {H : Fin 2 → κ → Equiv.Perm ι} (B : BlockCycle (Fin 2) κ (2 * d))
    (hr0 : B.rowIdx ⟨0, by omega⟩ = 0) (hcl : B.IsClosed H) :
    ∃ x : ι, (List.ofFn fun s : Fin d ↦
      (H 0 (B.colIdx ⟨2 * s.val, Nat.mul_lt_mul_of_pos_left s.isLt Nat.two_pos⟩))⁻¹ *
        H 0 (B.colIdx ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩) *
        ((H 1 (B.colIdx ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩))⁻¹ *
          H 1 (B.colIdx ⟨(2 * s.val + 2) % (2 * d),
            Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩))).prod x = x := by
  rw [rowIdx_eq_mod_two_of_zero hd B hr0] at hcl
  obtain ⟨x, hx⟩ := (BlockCycle.isClosed_iff _ _).mp hcl
  refine ⟨x, ?_⟩; rw [← inv_compositePerm_twoRowBlockCycle hd B.colIdx B.col_step_ne H]
  simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using hx.symm

private lemma isDihedrallyEquiv_utcbc_of_isUTCBC6Nat (cols : Fin 6 → ZMod 3 ⊕ ZMod 3)
    (hcols : ∀ t : Fin 6, cols ⟨(t.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ ≠ cols t)
    (hut : isUTCBC6Nat (encodeCol3 (cols 0)) (encodeCol3 (cols 1)) (encodeCol3 (cols 2))
      (encodeCol3 (cols 3)) (encodeCol3 (cols 4)) (encodeCol3 (cols 5)) = true) :
    ∃ k : ZMod 3, (twoRowBlockCycle (d := 3) (by decide) cols hcols).IsDihedrallyEquiv
      (utcbcBlockCycleX (m := 3) (by decide) k) := by
  simp only [isUTCBC6Nat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hut
  have mk6 {n0 n1 n2 n3 n4 n5 : ℕ} (h0 : encodeCol3 (cols 0) = n0) (h1 : encodeCol3 (cols 1) = n1)
      (h2 : encodeCol3 (cols 2) = n2) (h3 : encodeCol3 (cols 3) = n3)
      (h4 : encodeCol3 (cols 4) = n4) (h5 : encodeCol3 (cols 5) = n5) : cols =
      ![decodeCol3 n0, decodeCol3 n1, decodeCol3 n2, decodeCol3 n3, decodeCol3 n4, decodeCol3 n5] :=
    funext fun t ↦ by fin_cases t <;> (rw [← decodeCol3_encodeCol3 (cols _)]; simp [*])
  have hv (c : Fin 6 → ZMod 3 ⊕ ZMod 3)
      (hc : ∀ t : Fin 6, c ⟨(t.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ ≠ c t) (s : Fin 12) :
      (twoRowBlockCycle (d := 3) (by decide) c hc).visitedBlock s =
        (⟨s.val / 2 % 2, Nat.mod_lt _ Nat.two_pos⟩,
          c ⟨if s.val % 2 = 0 then s.val / 2 else (s.val / 2 + 1) % 6,
            by split_ifs <;> omega⟩) := by
    simp only [BlockCycle.visitedBlock_apply, BlockCycle.nextIdx_def, twoRowBlockCycle_rowIdx,
      twoRowBlockCycle_colIdx]; split_ifs <;> rfl
  have hu (k : ZMod 3) (s : Fin 12) :
      (utcbcBlockCycleX (m := 3) (by decide) k).visitedBlock s =
        (⟨s.val / 2 % 2, Nat.mod_lt _ Nat.two_pos⟩,
          let i := if s.val % 2 = 0 then s.val / 2 else (s.val / 2 + 1) % 6
          if i % 2 = 0 then Sum.inl ((i / 2 : ℕ) : ZMod 3)
          else Sum.inr (k - ((i / 2 : ℕ) : ZMod 3))) := by
    simp only [BlockCycle.visitedBlock_apply, BlockCycle.nextIdx_def, utcbcBlockCycleX_rowIdx,
      utcbcBlockCycleX_colIdx, utcbcCols_def]; split_ifs <;> rfl
  simp only [BlockCycle.isDihedrallyEquiv_iff]
  rcases hut with
      ⟨⟨⟨hc0, hc2⟩, hc4⟩, (⟨⟨hc1, hc3⟩, hc5⟩ | ⟨⟨hc1, hc3⟩, hc5⟩) | ⟨⟨hc1, hc3⟩, hc5⟩⟩ |
      ⟨⟨⟨hc0, hc2⟩, hc4⟩, (⟨⟨hc1, hc3⟩, hc5⟩ | ⟨⟨hc1, hc3⟩, hc5⟩) | ⟨⟨hc1, hc3⟩, hc5⟩⟩ <;>
    obtain rfl := mk6 hc0 hc1 hc2 hc3 hc4 hc5
  · exact ⟨0, 0, Or.inl fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩
  · exact ⟨1, 0, Or.inl fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩
  · exact ⟨2, 0, Or.inl fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩
  · exact ⟨0, 1, Or.inr fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩
  · exact ⟨1, 5, Or.inr fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩
  · exact ⟨2, 9, Or.inr fun s ↦ by simp only [hv, hu, decodeCol3]; revert s; decide⟩

private abbrev evalRow4 (H : Fin 2 → ZMod 3 ⊕ ZMod 3 → Equiv.Perm (ZMod 384))
    (h0 h0i h1 h1i : ℕ → ℕ × ℕ) (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 384) : Prop :=
  H 0 c x = (h0 (encodeCol3 c)).1 * x + (h0 (encodeCol3 c)).2 ∧
  (H 0 c)⁻¹ x = (h0i (encodeCol3 c)).1 * x + (h0i (encodeCol3 c)).2 ∧
  H 1 c x = (h1 (encodeCol3 c)).1 * x + (h1 (encodeCol3 c)).2 ∧
  (H 1 c)⁻¹ x = (h1i (encodeCol3 c)).1 * x + (h1i (encodeCol3 c)).2
private lemma closed_le_twelve_imp_utcbc {H : Fin 2 → ZMod 3 ⊕ ZMod 3 → Equiv.Perm (ZMod 384)}
    {h0 h0i h1 h1i : ℕ → ℕ × ℕ} (happly : ∀ c x, evalRow4 H h0 h0i h1 h1i c x)
    (hcheck : checkAll384 h0 h0i h1 h1i = true) {n : ℕ} (hn : 2 * n ≤ 12)
    (B : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) n) (hclosed : B.IsClosed H) :
    ∃ (hn_eq : n = 2 * 3) (k : ZMod 3),
      (hn_eq ▸ B).IsDihedrallyEquiv (utcbcBlockCycleX (m := 3) (by decide) k) := by
  have hpair (c₀ c₁ c₂ : ZMod 3 ⊕ ZMod 3) (x : ZMod 384) :
      ((H 0 c₀)⁻¹ * H 0 c₁ * ((H 1 c₁)⁻¹ * H 1 c₂)) x =
        ((affComp384 (affComp384 (h0i (encodeCol3 c₀)) (h0 (encodeCol3 c₁)))
          (affComp384 (h1i (encodeCol3 c₁)) (h1 (encodeCol3 c₂)))).1 : ZMod 384) * x +
        ((affComp384 (affComp384 (h0i (encodeCol3 c₀)) (h0 (encodeCol3 c₁)))
          (affComp384 (h1i (encodeCol3 c₁)) (h1 (encodeCol3 c₂)))).2 : ZMod 384) :=
    affComp384_eval (affComp384_eval (fun y ↦ (happly c₀ y).2.1) (fun y ↦ (happly c₁ y).1))
      (affComp384_eval (fun y ↦ (happly c₁ y).2.2.2) (fun y ↦ (happly c₂ y).2.2.1)) x
  have hnorm_row0 {d : ℕ} (hd : 1 ≤ d) (B₀ : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) (2 * d))
      (hB₀ : B₀.IsClosed H) : ∃ B₁ : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) (2 * d),
        B₁.rowIdx ⟨0, by omega⟩ = 0 ∧ B₁.IsClosed H ∧ (B₀ = B₁ ∨ B₀.shiftOne = B₁) := by
    rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) (B₀.rowIdx ⟨0, by omega⟩) with hr0 | hr1
    · exact ⟨B₀, hr0, hB₀, Or.inl rfl⟩
    · exact ⟨B₀.shiftOne, Fin.ext (by rw [shiftOne_rowIdx_zero_eq, hr1]; rfl),
        hB₀.shiftOne, Or.inr rfl⟩
  simp only [checkAll384, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcheck
  obtain ⟨⟨hc4, hc8⟩, hc12⟩ := hcheck
  rcases even_iff_exists_two_mul.mp B.even_of_fin_two with ⟨d, rfl⟩
  rcases (by have := B.two_le; omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · obtain ⟨B₁, hr0, hcl₁, _⟩ := hnorm_row0 (by decide) B hclosed
    obtain ⟨x, hinv⟩ := exists_fixed_twoRow_of_isClosed (by decide) B₁ hr0 hcl₁
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.isValue, Fin.val_zero] at hinv
    have hne01 : encodeCol3 (B₁.colIdx 0) ≠ encodeCol3 (B₁.colIdx 1) := fun h ↦
      B₁.col_step_ne 0 (encodeCol3_injective h.symm)
    have hfp := (hc4 _ (encodeCol3_lt _) _ (encodeCol3_lt _)).resolve_left hne01
    exact False.elim (no_fixed_point_of_hasFP384_false hfp x (by simpa [hpair] using hinv))
  · obtain ⟨B₁, hr0, hcl₁, _⟩ := hnorm_row0 (by decide) B hclosed
    have hexB : ∃ B' : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) 4,
        B'.rowIdx 0 = 0 ∧ B'.IsClosed H ∧ encodeCol3 (B'.colIdx 0) ≤ encodeCol3 (B'.colIdx 2) := by
      rcases le_total (encodeCol3 (B₁.colIdx 0)) (encodeCol3 (B₁.colIdx 2)) with hle | hle
      · exact ⟨B₁, hr0, hcl₁, hle⟩
      · exact ⟨B₁.shiftOne.shiftOne, shiftOne_shiftOne_rowIdx_zero B₁ hr0, hcl₁.shiftOne.shiftOne,
          by rwa [show B₁.shiftOne.shiftOne.colIdx 0 = B₁.colIdx 2 from
              congrArg B₁.colIdx (Fin.ext (by simp)),
            show B₁.shiftOne.shiftOne.colIdx 2 = B₁.colIdx 0 from
              congrArg B₁.colIdx (Fin.ext (by simp))]⟩
    obtain ⟨B', hr0', hcl', hmin⟩ := hexB
    obtain ⟨x, hinv⟩ := exists_fixed_twoRow_of_isClosed (d := 2) (by decide) B' hr0' hcl'
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.isValue, Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one] at hinv
    have hne (a b : Fin 4) (hab : b = ⟨(a.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) :
        encodeCol3 (B'.colIdx b) ≠ encodeCol3 (B'.colIdx a) := fun h ↦
      B'.col_step_ne a (hab ▸ encodeCol3_injective h)
    have hfp := (((hc8 _ (encodeCol3_lt _) _ (encodeCol3_lt _)).resolve_left (hne 0 1 rfl)
      _ (encodeCol3_lt _)).resolve_left (fun h ↦ h.elim (not_lt.mpr hmin) (hne 1 2 rfl))
      _ (encodeCol3_lt _)).resolve_left (fun h ↦ h.elim (hne 2 3 rfl) (hne 3 0 rfl).symm)
    have heval := affComp384_eval (hpair (B'.colIdx 0) (B'.colIdx 1) (B'.colIdx 2))
      (hpair (B'.colIdx 2) (B'.colIdx 3) (B'.colIdx 0)) x
    exact False.elim (no_fixed_point_of_hasFP384_false hfp x (heval.symm.trans hinv))
  · refine ⟨rfl, ?_⟩
    obtain ⟨B₁, hr0, hcl₁, hsh₀⟩ := hnorm_row0 (by decide) B hclosed
    let B₂ := B₁.shiftOne.shiftOne; let B₄ := B₂.shiftOne.shiftOne
    have hB2 := shift2_col6 B₁; obtain ⟨e0, e2, e4⟩ := shift2_col6 B₂
    have hexB : ∃ B' : BlockCycle (Fin 2) (ZMod 3 ⊕ ZMod 3) 6, B'.rowIdx 0 = 0 ∧ B'.IsClosed H ∧
        encodeCol3 (B'.colIdx 0) ≤ encodeCol3 (B'.colIdx 2) ∧
        encodeCol3 (B'.colIdx 0) ≤ encodeCol3 (B'.colIdx 4) ∧
        (∀ k, B'.IsDihedrallyEquiv (utcbcBlockCycleX (m := 3) (by decide) k) →
          B₁.IsDihedrallyEquiv (utcbcBlockCycleX (m := 3) (by decide) k)) := by
      let a0 := encodeCol3 (B₁.colIdx 0); let a2 := encodeCol3 (B₁.colIdx 2)
      let a4 := encodeCol3 (B₁.colIdx 4)
      rcases (by omega : (a0 ≤ a2 ∧ a0 ≤ a4) ∨ (a2 ≤ a4 ∧ a2 ≤ a0) ∨ (a4 ≤ a0 ∧ a4 ≤ a2)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨B₁, hr0, hcl₁, h1, h2, fun _ h ↦ h⟩
      · exact ⟨B₂, shiftOne_shiftOne_rowIdx_zero B₁ hr0, hcl₁.shiftOne.shiftOne,
          by rwa [hB2.1, hB2.2.1], by rwa [hB2.1, hB2.2.2], fun _ h ↦ h.of_shiftOne.of_shiftOne⟩
      · exact ⟨B₄, shiftOne_shiftOne_rowIdx_zero B₂ (shiftOne_shiftOne_rowIdx_zero B₁ hr0),
          hcl₁.shiftOne.shiftOne.shiftOne.shiftOne, by rwa [e0, hB2.2.1, e2, hB2.2.2],
          by rwa [e0, hB2.2.1, e4, hB2.1],
          fun _ h ↦ h.of_shiftOne.of_shiftOne.of_shiftOne.of_shiftOne⟩
    obtain ⟨B', hr0', hcl', hmin2, hmin4, hback⟩ := hexB
    obtain ⟨x, hinv⟩ := exists_fixed_twoRow_of_isClosed (d := 3) (by decide) B' hr0' hcl'
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.isValue, Fin.val_zero, Fin.val_succ] at hinv
    have hne (a b : Fin 6) (hab : b = ⟨(a.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) :
        encodeCol3 (B'.colIdx b) ≠ encodeCol3 (B'.colIdx a) := fun h ↦
      B'.col_step_ne a (hab ▸ encodeCol3_injective h)
    have hs5 := (((((hc12 _ (encodeCol3_lt _) _ (encodeCol3_lt _)).resolve_left (hne 0 1 rfl)
      _ (encodeCol3_lt _)).resolve_left (fun h ↦ h.elim (not_lt.mpr hmin2) (hne 1 2 rfl))
      _ (encodeCol3_lt _)).resolve_left (hne 2 3 rfl) _ (encodeCol3_lt _)).resolve_left
      (fun h ↦ h.elim (not_lt.mpr hmin4) (hne 3 4 rfl)) (encodeCol3 (B'.colIdx 5))
      (encodeCol3_lt _))
    rcases hs5 with ((h45 | h50) | hut) | hnofp
    · exact False.elim (hne 4 5 rfl h45)
    · exact False.elim ((hne 5 0 rfl).symm h50)
    · obtain ⟨k, hk⟩ := isDihedrallyEquiv_utcbc_of_isUTCBC6Nat B'.colIdx B'.col_step_ne hut
      rw [← rowIdx_eq_mod_two_of_zero (d := 3) (by decide) B' hr0'] at hk
      rcases hsh₀ with rfl | hsh
      · exact ⟨k, hback k hk⟩
      · have hB1 := hback k hk; rw [← hsh] at hB1; exact ⟨k, hB1.of_shiftOne⟩
    · have heval := affComp384_eval
        (affComp384_eval (hpair (B'.colIdx 0) (B'.colIdx 1) (B'.colIdx 2))
          (hpair (B'.colIdx 2) (B'.colIdx 3) (B'.colIdx 4)))
        (hpair (B'.colIdx 4) (B'.colIdx 5) (B'.colIdx 0)) x
      simp only [mul_assoc] at hinv heval; simp only [affComp384_assoc] at hnofp heval
      exact False.elim (no_fixed_point_of_hasFP384_false hnofp x (heval.symm.trans hinv))
private def tblF : ℕ → ℕ × ℕ | 0 => (221, 358) | 1 => (101, 314) | _ => (217, 92)
private def tblFi : ℕ → ℕ × ℕ | 0 => (245, 226) | 1 => (365, 206) | _ => (361, 196)
private def tblG : ℕ → ℕ × ℕ | 0 => (199, 303) | 1 => (169, 324) | _ => (343, 375)
private def tblGi : ℕ → ℕ × ℕ | 0 => (247, 39) | 1 => (25, 348) | _ => (103, 159)
private def tblX0 (c : ℕ) : ℕ × ℕ := if c < 3 then tblF c else tblG (c - 3)
private def tblX0i (c : ℕ) : ℕ × ℕ := if c < 3 then tblFi c else tblGi (c - 3)
private def tblX1 (c : ℕ) : ℕ × ℕ := if c < 3 then tblF ((c + 2) % 3) else tblG ((c - 1) % 3)
private def tblX1i (c : ℕ) : ℕ × ℕ := if c < 3 then tblFi ((c + 2) % 3) else tblGi ((c - 1) % 3)
private def tblZ0 (c : ℕ) : ℕ × ℕ := if c < 3 then tblGi ((3 - c) % 3) else tblFi ((6 - c) % 3)
private def tblZ0i (c : ℕ) : ℕ × ℕ := if c < 3 then tblG ((3 - c) % 3) else tblF ((6 - c) % 3)
private def tblZ1 (c : ℕ) : ℕ × ℕ := if c < 3 then tblGi ((4 - c) % 3) else tblFi ((7 - c) % 3)
private def tblZ1i (c : ℕ) : ℕ × ℕ := if c < 3 then tblG ((4 - c) % 3) else tblF ((7 - c) % 3)

/-- **Table II $P = 384$ APM Theorem (`\label{tab:015542_17Apr25}`, `main.tex:1524`)**:
`(tableII384F, tableII384G)` satisfies all APM design criteria (a)–(c) for $J = 2, L = 6$. -/
theorem satisfiesAPMCriteria_tableII384 :
    SatisfiesAPMCriteria (by decide) tableII384F tableII384G where
  mem_affine i := by
    rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;> simp only [tableII384F, tableII384G, ↓reduceIte,
        (by decide : (1 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 0),
        (by decide : (2 : ZMod 3) ≠ 1)] <;> exact affinePerm_mem_affinePermSubgroup _ _
  orthogonal := by
    rw [isOrthogonalProtographPair_two_three_iff]; intro i j
    rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (simp only [tableII384F, tableII384G, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0),
        (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1), commute_affinePerm_iff]
       decide)
  noncomm_f := ⟨0, 1, by
    simp only [tableII384F, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0), commute_affinePerm_iff]
    decide⟩
  noncomm_g := ⟨0, 1, by
    simp only [tableII384G, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0), commute_affinePerm_iff]
    decide⟩
  unique_min_cycles n hn := by
    have hz3 : (0 - (1 : ZMod 3)) = 2 ∧ (1 - (1 : ZMod 3)) = 0 ∧ (2 - (1 : ZMod 3)) = 1 ∧
        -((0 : ZMod 3)) = 0 ∧ -((1 : ZMod 3)) = 2 ∧ -((2 : ZMod 3)) = 1 := by decide
    have hXZ (c : ZMod 3 ⊕ ZMod 3) (x : ZMod 384) :
      evalRow4 (protographPermArrayX 2 tableII384F tableII384G) tblX0 tblX0i tblX1 tblX1i c x ∧
      evalRow4 (protographPermArrayZ 2 tableII384F tableII384G) tblZ0 tblZ0i tblZ1 tblZ1i c x := by
      rcases c with i | i <;>
        rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        (simp only [evalRow4, protographPermArrayX_inl, protographPermArrayX_inr,
          protographPermArrayZ_inl, protographPermArrayZ_inr, inv_inv, encodeCol3,
          (by decide : (0 : ZMod 3).val = 0), (by decide : (1 : ZMod 3).val = 1),
          (by decide : (2 : ZMod 3).val = 2), Fin.val_zero, Fin.val_one, Nat.cast_zero,
          Nat.cast_one, sub_zero, hz3.1, hz3.2.1, hz3.2.2.1, hz3.2.2.2.1, hz3.2.2.2.2.1,
          hz3.2.2.2.2.2, tableII384F_apply, tableII384F_inv_apply, tableII384G_apply,
          tableII384G_inv_apply, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0),
          (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1)]
         dsimp [tblX0, tblX0i, tblX1, tblX1i, tblZ0, tblZ0i, tblZ1, tblZ1i, tblF, tblFi, tblG,
           tblGi]; norm_num)
    refine ⟨fun B hB ↦ closed_le_twelve_imp_utcbc (fun c x ↦ (hXZ c x).1) (by decide) hn B hB,
      fun B hB ↦ ?_⟩
    obtain ⟨hn_eq, k, hk⟩ := closed_le_twelve_imp_utcbc (fun c x ↦ (hXZ c x).2) (by decide) hn B hB
    exact ⟨hn_eq, k, (utcbcBlockCycleZ_eq_utcbcBlockCycleX (by decide) k).symm ▸ hk⟩

/-- Both $\hat{H}_X$ and $\hat{H}_Z$ of the Table II $P = 384$ code satisfy binary orthogonality,
extended Tanner girth $12$, and distinct UTCBC check rows for every $k \in \mathrm{ZMod}\ 3$. -/
theorem egirth_tableII384_eq_twelve :
    expandPermArray (protographPermArrayX 2 tableII384F tableII384G) *
        (expandPermArray (protographPermArrayZ 2 tableII384F tableII384G))ᵀ = 0 ∧
      (tannerGraph (expandPermArray (protographPermArrayX 2 tableII384F tableII384G))).egirth = 12 ∧
      (tannerGraph (expandPermArray (protographPermArrayZ 2 tableII384F tableII384G))).egirth = 12 ∧
      ∀ k : ZMod 3, HasDistinctUTCBCRows tableII384F tableII384G k ∧
        HasDistinctUTCBCRowsZ tableII384F tableII384G k :=
  ⟨expandPermArray_protographPermArrayX_mul_transpose_Z 2 _ _
      satisfiesAPMCriteria_tableII384.orthogonal,
    satisfiesAPMCriteria_tableII384.egirth_eq_twelve_and_distinctRows⟩

end Papers.arxiv_2506_15636
end
