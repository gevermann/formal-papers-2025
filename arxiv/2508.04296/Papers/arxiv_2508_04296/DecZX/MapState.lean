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

public import Papers.arxiv_2508_04296.DecZX.FourierDiscard

/-!
# Map/State Duality (Proposition 13)

This module formalizes compact-closed `n`-wire snake equations and map/state duality
(Proposition 13, `prop:mapstate`, `main.tex:436-443`):
- `cupN_succ_eq`, `capN_succ_eq`, `cupN_add`, `capN_add`: decompositions of `cupN` and `capN`.
- `snakeN_left`, `snakeN_right`: `n`-wire compact-closed snake identities.
- `nameDiag`, `unnameDiag`: map/state duality `DecZX n m ↔ DecZX 0 (m + n)` with
  `unnameDiag_nameDiag`, `nameDiag_unnameDiag`, `interp_nameDiag`, `interp_unnameDiag`,
  `matSupport_eq_vecSupport_nameDiag`, and `hasAffineSupport_iff_nameDiag`.
- `prop_mapstate`: Proposition 13 (`D₁ ≋ D₂ ↔ nameDiag D₁ ≋ nameDiag D₂` and
  `D₁.interp = D₂.interp ↔ (nameDiag D₁).interp = (nameDiag D₂).interp`).
- `nameDiag_par`, `nameDiag_seq`: structural compatibility of `nameDiag` with `par` and `seq`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Map/state duality definitions and semantics -/

/-- Name (state dual) `⌈D⌉ : 0 → m + n` of a diagram `D : n → m` (`prop:mapstate`,
`main.tex:436-443`), obtained by bending the `n` input wires to the bottom-right via `cupN n`. -/
@[expose] def nameDiag {n m : ℕ} (D : DecZX n m) : DecZX 0 (m + n) :=
  seq (cupN n) (par D (idDiag n))

theorem nameDiag_eq_seq {n m : ℕ} (D : DecZX n m) :
    nameDiag D = seq (cupN n) (par D (idDiag n)) := by rfl

/-- Map dual `⌊S⌋ : n → m` of a state `S : 0 → m + n`, inverse to `nameDiag` via `capN n`. -/
@[expose] def unnameDiag {n m : ℕ} (S : DecZX 0 (m + n)) : DecZX n m :=
  seq (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n)))
    (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n)))

theorem unnameDiag_eq_seq {n m : ℕ} (S : DecZX 0 (m + n)) :
    unnameDiag S =
      seq (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n)))
        (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) := by rfl

theorem interp_nameDiag {n m : ℕ} (D : DecZX n m) (w : QubitBasis (m + n)) (z : QubitBasis 0) :
    (nameDiag D).interp w z =
      ((2 : ℝ≥0) ^ n)⁻¹ * D.interp (splitBasis m n w).1 (splitBasis m n w).2 := by
  simp only [nameDiag, interp_seq, interp_cupN, interp_par, interp_idDiag, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, tensorMat_apply, Matrix.one_apply]
  set u := (splitBasis m n w).1
  set v := (splitBasis m n w).2
  rw [Finset.sum_eq_single ((splitBasis n n).symm (v, v))]
  · simp [Equiv.apply_symm_apply, mul_comm]
  · intro b _ hb
    by_cases h1 : (splitBasis n n b).1 = (splitBasis n n b).2
    · have hne : (splitBasis n n b).2 ≠ v := by
        intro hv
        apply hb
        apply (splitBasis n n).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (h1.trans hv) hv
      simp [hne.symm]
    · simp [h1]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem interp_unnameDiag {n m : ℕ} (S : DecZX 0 (m + n)) (u : QubitBasis m) (v : QubitBasis n) :
    (unnameDiag S).interp u v =
      (2 : ℝ≥0) ^ n * S.interp ((splitBasis m n).symm (u, v)) 0 := by
  simp only [unnameDiag, interp_seq, interp_castDiag, interp_par, interp_idDiag, interp_capN,
    Matrix.mul_apply, castMat_apply, tensorMat_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  let w0 : QubitBasis (m + (n + n)) :=
    (splitBasis m (n + n)).symm (u, (splitBasis n n).symm (v, v))
  have hrf : (castBasis (rfl : m + (n + n) = m + (n + n))).symm w0 = w0 := by
    funext i; rw [castBasis_symm_apply]; rfl
  have hcast_u : (splitBasis m 0 ((castBasis (Nat.add_zero m)).symm u)).1 = u := by
    funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
  have hcast_v : (splitBasis 0 n ((castBasis (Nat.zero_add n)).symm v)).2 = v := by
    funext i; rw [splitBasis_apply_snd, castBasis_symm_apply]; congr 1; exact Fin.ext (by simp)
  have hsplit_w0 :
      splitBasis (m + n) n ((castBasis (Nat.add_assoc m n n)).symm w0) =
        ((splitBasis m n).symm (u, v), v) := by
    refine Prod.ext ?_ ?_
    · funext i
      rw [splitBasis_apply_fst, castBasis_symm_apply]
      by_cases hi : i.val < m
      · dsimp only [w0]
        rw [splitBasis_symm_apply_lt _ _ _ (by simp [hi])]
        rw [splitBasis_symm_apply_lt _ _ _ hi]
        congr 1
      · dsimp only [w0]
        rw [splitBasis_symm_apply_ge _ _ _ (by simp; omega)]
        rw [splitBasis_symm_apply_lt _ _ _ (by have := i.isLt; simp; omega)]
        rw [splitBasis_symm_apply_ge _ _ _ (by omega)]
        congr 1
    · funext j
      rw [splitBasis_apply_snd, castBasis_symm_apply]
      dsimp only [w0]
      rw [splitBasis_symm_apply_ge _ _ _ (by simp; omega)]
      rw [splitBasis_symm_apply_ge _ _ _ (by simp; omega)]
      congr 1; exact Fin.ext (by simp; omega)
  rw [Finset.sum_eq_single w0]
  · rw [hrf, hcast_u, hcast_v, hsplit_w0]
    have hsp : splitBasis m (n + n) w0 = (u, (splitBasis n n).symm (v, v)) :=
      Equiv.apply_symm_apply _ _
    have h0 : (splitBasis 0 n ((castBasis (Nat.zero_add n)).symm v)).1 = 0 := Subsingleton.elim _ _
    rw [hsp, h0]
    simp [Equiv.apply_symm_apply]
  · intro b _ hb
    have hrfb : (castBasis (rfl : m + (n + n) = m + (n + n))).symm b = b := by
      funext i; rw [castBasis_symm_apply]; rfl
    rw [hrfb, hcast_u, hcast_v]
    by_cases h1 : u = (splitBasis m (n + n) b).1
    · by_cases h2 : (splitBasis n n (splitBasis m (n + n) b).2).1 =
          (splitBasis n n (splitBasis m (n + n) b).2).2
      · have hne : (splitBasis (m + n) n ((castBasis (Nat.add_assoc m n n)).symm b)).2 ≠ v := by
          intro hv
          apply hb
          apply (splitBasis m (n + n)).injective
          rw [Equiv.apply_symm_apply]
          refine Prod.ext h1.symm ?_
          apply (splitBasis n n).injective
          rw [Equiv.apply_symm_apply]
          have h2' : (splitBasis n n (splitBasis m (n + n) b).2).2 = v := by
            funext j
            have hj := congr_fun hv j
            rw [splitBasis_apply_snd, castBasis_symm_apply] at hj
            rw [splitBasis_apply_snd, splitBasis_apply_snd]
            convert hj using 2
            exact Fin.ext (by simp; omega)
          exact Prod.ext (h2.trans h2') h2'
        simp [hne]
      · simp [h2]
    · simp [h1]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem matSupport_eq_vecSupport_nameDiag {n m : ℕ} (D : DecZX n m) :
    matSupport D.interp = vecSupport (fun w ↦ (nameDiag D).interp w 0) := by
  ext w
  simp only [mem_matSupport, mem_vecSupport, interp_nameDiag, ne_eq, mul_eq_zero, inv_eq_zero,
    pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, false_or]

theorem hasAffineSupport_iff_nameDiag {n m : ℕ} (D : DecZX n m) :
    HasAffineSupport D.interp ↔ HasAffineSupport (nameDiag D).interp := by
  rw [hasAffineSupport_iff, hasAffineSupport_iff]
  have hvec : matSupport (nameDiag D).interp =
      (castBasis (Nat.add_zero (m + n))) '' vecSupport (fun w ↦ (nameDiag D).interp w 0) := by
    ext w
    simp only [mem_matSupport, Set.mem_image, mem_vecSupport]
    constructor
    · intro hw
      refine ⟨(castBasis (Nat.add_zero (m + n))).symm w, ?_, Equiv.apply_symm_apply _ _⟩
      have h1 : (splitBasis (m + n) 0 w).1 = (castBasis (Nat.add_zero (m + n))).symm w := by
        funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
      have h2 : (splitBasis (m + n) 0 w).2 = 0 := Subsingleton.elim _ _
      rwa [← h1, ← h2]
    · rintro ⟨w', hw', rfl⟩
      have h1 : (splitBasis (m + n) 0 (castBasis (Nat.add_zero (m + n)) w')).1 = w' := by
        funext i; rw [splitBasis_apply_fst, castBasis_apply]; rfl
      have h2 : (splitBasis (m + n) 0 (castBasis (Nat.add_zero (m + n)) w')).2 = 0 :=
        Subsingleton.elim _ _
      rwa [h1, h2]
  rw [matSupport_eq_vecSupport_nameDiag, hvec]
  let eL : QubitBasis (m + n) ≃ₗ[ZMod 2] QubitBasis ((m + n) + 0) :=
    { toFun := castBasis (Nat.add_zero (m + n))
      invFun := (castBasis (Nat.add_zero (m + n))).symm
      left_inv := Equiv.symm_apply_apply _
      right_inv := Equiv.apply_symm_apply _
      map_add' := fun x y ↦ by funext i; simp
      map_smul' := fun r x ↦ by funext i; simp }
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map eL.toAffineMap, ?_⟩
    rw [AffineSubspace.coe_map, hs]
    rfl
  · rintro ⟨s, hs⟩
    refine ⟨s.map eL.symm.toAffineMap, ?_⟩
    rw [AffineSubspace.coe_map, hs]
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have hyx : y = x := by
        simpa [eL, LinearMap.toAffineMap] using hxy
      rwa [← hyx]
    · intro hx
      exact ⟨castBasis (Nat.add_zero (m + n)) x, ⟨x, hx, rfl⟩,
        by simp [eL, LinearMap.toAffineMap]⟩

namespace DiagramEq

/-! ### `cupN` / `capN` block decompositions and `n`-wire snake equations -/

theorem cupN_succ_eq (n : ℕ) :
    cupN (n + 1) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) (midSwapBlock n n 1 1) :=
  seq_cong (refl _) (pairLastPerm_symm_eq_midSwapBlock n)

theorem capN_succ_eq (n : ℕ) :
    capN (n + 1) ≋
      seq (midSwapBlock n 1 n 1) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) :=
  seq_cong (pairLastPerm_eq_midSwapBlock n) (refl _)

private theorem triple_midSwap_assoc (n : ℕ) :
    seq (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
          (midSwapBlock (n + n) n 2 1))
        (castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))
          (par (midSwapBlock n n 1 1) (idDiag (n + 1)))) ≋
    seq (midSwapBlock n (n + n) 1 2) (par (idDiag (n + 1)) (midSwapBlock n n 1 1)) := by
  let h_in : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2) := by omega
  let h1 : (n + (n + n)) + (1 + 2) = ((n + n) + (1 + 1)) + (n + 1) := by omega
  let h2 : ((n + n) + (1 + 1)) + (n + 1) = (n + 1) + ((n + 1) + (n + 1)) := by omega
  let hq1 : (n + (n + n)) + (1 + 2) = (n + 1) + ((n + n) + (1 + 1)) := by omega
  let hq2 : (n + 1) + ((n + n) + (1 + 1)) = (n + 1) + ((n + 1) + (n + 1)) := by omega
  let σ₁ : Equiv.Perm (Fin ((n + (n + n)) + (1 + 2))) :=
    (finCongr h_in).symm.trans ((midSwapPerm (n + n) n 2 1).trans (finCongr h_in))
  let σ₂ : Equiv.Perm (Fin (((n + n) + (1 + 1)) + (n + 1))) :=
    sumPerm (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1)))
  let τ₁ : Equiv.Perm (Fin ((n + (n + n)) + (1 + 2))) := midSwapPerm n (n + n) 1 2
  let τ₂ : Equiv.Perm (Fin ((n + 1) + ((n + n) + (1 + 1)))) :=
    sumPerm (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1)
  have hP1 : castDiag h_in rfl (midSwapBlock (n + n) n 2 1) ≋
      castDiag rfl h1 (permDiag σ₁) := by
    have h := castDiag_cong h_in rfl (midSwapBlock_eq_permDiag (n + n) n 2 1)
    rw [castDiag_comp] at h
    have hsplit : castDiag h_in (by omega : ((n + n) + n) + (2 + 1) = ((n + n) + 2) + (n + 1))
          (permDiag (midSwapPerm (n + n) n 2 1)) =
        castDiag rfl h1 (castDiag h_in h_in (permDiag (midSwapPerm (n + n) n 2 1))) := by
      rw [castDiag_comp]
    rw [hsplit, castDiag_permDiag_eq] at h
    exact h
  have hP2 : castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))
        (par (midSwapBlock n n 1 1) (idDiag (n + 1))) ≋
      castDiag rfl h2 (permDiag σ₂) := by
    have h := trans (par_cong (midSwapBlock_eq_permDiag n n 1 1) (symm (perm_id (n + 1))))
      (permDiag_par_cast (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1)) (rfl : n + 1 = n + 1)
        (midSwapPerm n n 1 1) (1 : Equiv.Perm (Fin (n + 1))))
    have hc := castDiag_cong rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1)) h
    rw [castDiag_comp] at hc
    exact hc
  have hQ2 : par (idDiag (n + 1)) (midSwapBlock n n 1 1) ≋
      castDiag rfl hq2 (permDiag τ₂) :=
    trans (par_cong (symm (perm_id (n + 1))) (midSwapBlock_eq_permDiag n n 1 1))
      (permDiag_par_cast (rfl : n + 1 = n + 1) (by omega : (n + n) + (1 + 1) = (n + 1) + (n + 1))
        (1 : Equiv.Perm (Fin (n + 1))) (midSwapPerm n n 1 1))
  have hLHS := trans (seq_cong hP1 hP2) (permDiag_seq_cast h1 h2 σ₁ σ₂)
  have hRHS := trans (seq_cong (midSwapBlock_eq_permDiag n (n + n) 1 2) hQ2)
    (permDiag_seq_cast hq1 hq2 τ₁ τ₂)
  have hpeq :
      ((finCongr h1).trans (σ₂.trans (finCongr h1).symm)) * σ₁ =
      ((finCongr hq1).trans (τ₂.trans (finCongr hq1).symm)) * τ₁ := by
    ext i
    have hi : i.val < 3 * n + 3 := by have := i.isLt; omega
    simp only [σ₁, σ₂, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast, sumPerm_val, Equiv.Perm.one_apply, midSwapPerm_apply]
    grind (splits := 20)
  rw [hpeq] at hLHS
  exact trans hLHS (symm hRHS)

/-- Left `n`-wire snake equation: `(cupN n ⊗ id_n) ; (id_n ⊗ capN n) ≋ id_n`. -/
theorem snakeN_left (n : ℕ) :
    seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
      (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) ≋ idDiag n := by
  induction n with
  | zero =>
    exact trans (seq_cong (par_empty_left empty) (par_empty_left empty)) (seq_id_left empty)
  | succ n ih =>
    have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
      trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
    have hstep1 :
        castDiag (Nat.zero_add (n + 1)) (Nat.add_assoc (n + 1) (n + 1) (n + 1))
          (par (cupN (n + 1)) (idDiag (n + 1))) ≋
        seq (par (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
              (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire)))
            (seq (midSwapBlock n (n + n) 1 2)
              (par (idDiag (n + 1)) (midSwapBlock n n 1 1))) := by
      have hL1 : par (cupN (n + 1)) (idDiag (n + 1)) ≋
          seq (par (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) (par (idDiag n) wire))
            (par (midSwapBlock n n 1 1) (idDiag (n + 1))) :=
        trans (par_cong (cupN_succ_eq n) (trans hid (symm (seq_id_right _))))
          (symm (interchange _ _ _ _))
      have hsw := midSwapBlock_nat (cupN n) (idDiag n) cup wire
      have hms0 : midSwapBlock 0 n 0 1 ≋
          castDiag rfl (by omega : (0 + n) + (0 + 1) = (0 + 0) + (n + 1))
            (idDiag ((0 + n) + (0 + 1))) := midSwapBlock_zero_c 0 n 1
      have htop : castDiag (Nat.zero_add (n + 1)) rfl
            (par (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) (par (idDiag n) wire)) ≋
          seq (par (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
                (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire)))
              (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
                (midSwapBlock (n + n) n 2 1)) := by
        have h1 := trans (seq_cong (symm hms0) (refl _)) (symm hsw)
        have hc := castDiag_cong (by omega : (0 + n) + (0 + 1) = n + 1) rfl h1
        rw [castDiag_seq (by omega : (0 + n) + (0 + 1) = n + 1)
          (by omega : (0 + 0) + (n + 1) = (0 + 0) + (n + 1)) rfl, castDiag_comp] at hc
        have hpc1 : castDiag (by omega : (0 + 0) + (n + 1) = 0 + (n + 1)) rfl
              (par (par (cupN n) cup) (par (idDiag n) wire)) =
            par (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) (par (idDiag n) wire) :=
          castDiag_par (by omega : 0 + 0 = 0) (rfl : (n + n) + 2 = (n + n) + 2)
            (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1) (par (cupN n) cup) (par (idDiag n) wire)
        have hid_c : seq (castDiag (by omega : (0 + n) + (0 + 1) = n + 1)
              (by omega : (0 + n) + (0 + 1) = (0 + 0) + (n + 1))
              (idDiag ((0 + n) + (0 + 1))))
              (par (par (cupN n) cup) (par (idDiag n) wire)) ≋
            castDiag (Nat.zero_add (n + 1)) rfl
              (par (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))
                (par (idDiag n) wire)) := by
          have hi : ∀ {a b c : ℕ} (h1 : a = b) (h2 : a = c),
              castDiag h1 h2 (idDiag a) = castDiag (h2.symm.trans h1) rfl (idDiag c) := by
            intro a b c h1 h2; subst h1; subst h2; rfl
          have hcs : castDiag (by omega : (0 + 0) + (n + 1) = n + 1) rfl
                (seq (idDiag ((0 + 0) + (n + 1)))
                  (par (par (cupN n) cup) (par (idDiag n) wire))) =
              seq (castDiag (by omega : (0 + 0) + (n + 1) = n + 1) rfl
                  (idDiag ((0 + 0) + (n + 1))))
                (par (par (cupN n) cup) (par (idDiag n) wire)) :=
            castDiag_seq (by omega : (0 + 0) + (n + 1) = n + 1) rfl rfl _ _
          rw [hi, ← hcs, ← hpc1, castDiag_comp]
          exact castDiag_cong (by omega : (0 + 0) + (n + 1) = n + 1) rfl (seq_id_left _)
        have hpc2 : castDiag (by omega : (0 + n) + (0 + 1) = n + 1)
              (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2))
              (par (par (cupN n) (idDiag n)) (par cup wire)) =
            par (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
              (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire)) :=
          castDiag_par (Nat.zero_add n) (Nat.add_assoc n n n) (by omega : 0 + 1 = 1)
            (by omega : 2 + 1 = 1 + 2) (par (cupN n) (idDiag n)) (par cup wire)
        have hR : castDiag (by omega : (0 + n) + (0 + 1) = n + 1) rfl
              (seq (par (par (cupN n) (idDiag n)) (par cup wire))
                (midSwapBlock (n + n) n 2 1)) =
            seq (par (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
                  (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire)))
                (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
                  (midSwapBlock (n + n) n 2 1)) := by
          rw [castDiag_seq (by omega : (0 + n) + (0 + 1) = n + 1)
            (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl, hpc2]
        rw [hR] at hc
        exact trans (symm hid_c) hc
      have hL1c := castDiag_cong (Nat.zero_add (n + 1)) (Nat.add_assoc (n + 1) (n + 1) (n + 1)) hL1
      rw [castDiag_seq (Nat.zero_add (n + 1)) rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))] at hL1c
      exact trans hL1c (trans (seq_cong htop (refl _))
        (trans (seq_assoc _ _ _) (seq_cong (refl _) (triple_midSwap_assoc n))))
    have hstep2 :
        seq (seq (midSwapBlock n (n + n) 1 2) (par (idDiag (n + 1)) (midSwapBlock n n 1 1)))
          (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (capN (n + 1)))) ≋
        par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
          (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)) := by
      have hmid_cancel :
          seq (par (idDiag (n + 1)) (midSwapBlock n n 1 1))
            (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (capN (n + 1)))) ≋
          castDiag rfl (Nat.add_zero (n + 1))
            (par (par (idDiag n) wire)
              (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))) := by
        have hc : seq (par (idDiag (n + 1)) (midSwapBlock n n 1 1))
              (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (capN (n + 1)))) =
            castDiag rfl (Nat.add_zero (n + 1))
              (seq (par (idDiag (n + 1)) (midSwapBlock n n 1 1))
                (par (idDiag (n + 1)) (capN (n + 1)))) :=
          (castDiag_seq rfl rfl (Nat.add_zero (n + 1)) _ _).symm
        rw [hc]
        refine castDiag_cong rfl (Nat.add_zero (n + 1)) (trans (interchange _ _ _ _)
          (par_cong (trans (seq_id_left _) hid) ?_))
        exact trans (seq_cong (refl _) (capN_succ_eq n))
          (trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (midSwapBlock_self n n 1 1) (refl _)) (seq_id_left _)))
      have hnat := symm (midSwapBlock_nat (idDiag n) (capN n) wire cap)
      have hms0 : midSwapBlock n 0 1 0 ≋
          castDiag rfl (by omega : (n + 0) + (1 + 0) = (n + 1) + (0 + 0))
            (idDiag ((n + 0) + (1 + 0))) := midSwapBlock_zero_b n 1 0
      have hbot : seq (midSwapBlock n (n + n) 1 2)
            (castDiag rfl (Nat.add_zero (n + 1))
              (par (par (idDiag n) wire)
                (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)))) ≋
          par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)) := by
        have hpc : castDiag rfl (by omega : (n + 1) + (0 + 0) = (n + 1) + 0)
              (par (par (idDiag n) wire) (par (capN n) cap)) =
            par (par (idDiag n) wire) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) :=
          castDiag_par (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1)
            (rfl : (n + n) + 2 = (n + n) + 2) (by omega : 0 + 0 = 0)
            (par (idDiag n) wire) (par (capN n) cap)
        rw [← hpc, castDiag_comp]
        have h := trans hnat (seq_cong (refl _) hms0)
        rw [seq_castDiag_id_right] at h
        have hc := castDiag_cong rfl (by omega : (n + 1) + (0 + 0) = n + 1)
          (trans h (castDiag_cong rfl _ (seq_id_right _)))
        rw [castDiag_seq rfl rfl (by omega : (n + 1) + (0 + 0) = n + 1), castDiag_comp] at hc
        have hpc2 : castDiag rfl (by omega : (n + 0) + (1 + 0) = n + 1)
              (par (par (idDiag n) (capN n)) (par wire cap)) =
            par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap)) :=
          castDiag_par (rfl : n + (n + n) = n + (n + n)) (Nat.add_zero n)
            (rfl : 1 + 2 = 1 + 2) (by omega : 1 + 0 = 1) (par (idDiag n) (capN n)) (par wire cap)
        rw [hpc2] at hc
        exact hc
      exact trans (seq_assoc _ _ _) (trans (seq_cong (refl _) hmid_cancel) hbot)
    calc seq (castDiag (Nat.zero_add (n + 1)) (Nat.add_assoc (n + 1) (n + 1) (n + 1))
              (par (cupN (n + 1)) (idDiag (n + 1))))
            (castDiag rfl (Nat.add_zero (n + 1)) (par (idDiag (n + 1)) (capN (n + 1))))
        ≋ seq (par (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
                (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire)))
            (par (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
              (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap))) :=
          trans (seq_cong hstep1 (refl _)) (trans (seq_assoc _ _ _) (seq_cong (refl _) hstep2))
      _ ≋ par (seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
                (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))))
            (seq (castDiag (by omega : 0 + 1 = 1) (by omega : 2 + 1 = 1 + 2) (par cup wire))
              (castDiag rfl (by omega : 1 + 0 = 1) (par wire cap))) := interchange _ _ _ _
      _ ≋ par (idDiag n) wire := par_cong ih snake_left
      _ ≋ idDiag (n + 1) := trans (par_cong (refl _) (symm idDiag_one)) (idDiag_add n 1)

/-- Right `n`-wire snake equation: `(id_n ⊗ cupN n) ; (capN n ⊗ id_n) ≋ id_n`. -/
theorem snakeN_right (n : ℕ) :
    seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
      (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n))) ≋
      idDiag n := by
  induction n with
  | zero =>
    exact trans (seq_cong (par_empty_left empty) (par_empty_left empty)) (seq_id_left empty)
  | succ n ih =>
    have hid : idDiag (n + 1) ≋ par (idDiag n) wire :=
      trans (symm (idDiag_add n 1)) (par_cong (refl (idDiag n)) idDiag_one)
    have hstep1 :
        castDiag (Nat.add_zero (n + 1)) rfl (par (idDiag (n + 1)) (cupN (n + 1))) ≋
        seq (par (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
              (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup)))
            (seq (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
                  (midSwapBlock (n + n) n 2 1))
              (castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1))))) := by
      have hL1 : par (idDiag (n + 1)) (cupN (n + 1)) ≋
          seq (par (par (idDiag n) wire)
                (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)))
            (par (idDiag (n + 1)) (midSwapBlock n n 1 1)) :=
        trans (par_cong (trans hid (symm (seq_id_right _))) (cupN_succ_eq n))
          (symm (interchange _ _ _ _))
      have hsw := midSwapBlock_nat (idDiag n) (cupN n) wire cup
      have hms0 : midSwapBlock n 0 1 0 ≋
          castDiag rfl (by omega : (n + 0) + (1 + 0) = (n + 1) + (0 + 0))
            (idDiag ((n + 0) + (1 + 0))) := midSwapBlock_zero_b n 1 0
      have htop : castDiag (Nat.add_zero (n + 1)) rfl
            (par (par (idDiag n) wire)
              (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))) ≋
          seq (par (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
                (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup)))
              (midSwapBlock n (n + n) 1 2) := by
        have h1 := trans (seq_cong (symm hms0) (refl _)) (symm hsw)
        have hc := castDiag_cong (by omega : (n + 0) + (1 + 0) = n + 1) rfl h1
        rw [castDiag_seq (by omega : (n + 0) + (1 + 0) = n + 1)
          (by omega : (n + 1) + (0 + 0) = (n + 1) + (0 + 0)) rfl, castDiag_comp] at hc
        have hpc1 : castDiag (by omega : (n + 1) + (0 + 0) = (n + 1) + 0) rfl
              (par (par (idDiag n) wire) (par (cupN n) cup)) =
            par (par (idDiag n) wire) (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup)) :=
          castDiag_par (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1)
            (by omega : 0 + 0 = 0) (rfl : (n + n) + 2 = (n + n) + 2)
            (par (idDiag n) wire) (par (cupN n) cup)
        have hid_c : seq (castDiag (by omega : (n + 0) + (1 + 0) = n + 1)
              (by omega : (n + 0) + (1 + 0) = (n + 1) + (0 + 0))
              (idDiag ((n + 0) + (1 + 0))))
              (par (par (idDiag n) wire) (par (cupN n) cup)) ≋
            castDiag (Nat.add_zero (n + 1)) rfl
              (par (par (idDiag n) wire)
                (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n) cup))) := by
          have hi : ∀ {a b c : ℕ} (h1 : a = b) (h2 : a = c),
              castDiag h1 h2 (idDiag a) = castDiag (h2.symm.trans h1) rfl (idDiag c) := by
            intro a b c h1 h2; subst h1; subst h2; rfl
          have hcs : castDiag (by omega : (n + 1) + (0 + 0) = n + 1) rfl
                (seq (idDiag ((n + 1) + (0 + 0)))
                  (par (par (idDiag n) wire) (par (cupN n) cup))) =
              seq (castDiag (by omega : (n + 1) + (0 + 0) = n + 1) rfl
                  (idDiag ((n + 1) + (0 + 0))))
                (par (par (idDiag n) wire) (par (cupN n) cup)) :=
            castDiag_seq (by omega : (n + 1) + (0 + 0) = n + 1) rfl rfl _ _
          rw [hi, ← hcs, ← hpc1, castDiag_comp]
          exact castDiag_cong (by omega : (n + 1) + (0 + 0) = n + 1) rfl (seq_id_left _)
        have hpc2 : castDiag (by omega : (n + 0) + (1 + 0) = n + 1) rfl
              (par (par (idDiag n) (cupN n)) (par wire cup)) =
            par (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
              (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup)) :=
          castDiag_par (Nat.add_zero n) (rfl : n + (n + n) = n + (n + n))
            (by omega : 1 + 0 = 1) (rfl : 1 + 2 = 1 + 2)
            (par (idDiag n) (cupN n)) (par wire cup)
        have hR : castDiag (by omega : (n + 0) + (1 + 0) = n + 1) rfl
              (seq (par (par (idDiag n) (cupN n)) (par wire cup))
                (midSwapBlock n (n + n) 1 2)) =
            seq (par (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
                  (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup)))
                (midSwapBlock n (n + n) 1 2) := by
          rw [castDiag_seq (by omega : (n + 0) + (1 + 0) = n + 1) rfl rfl, hpc2]
          rfl
        rw [hR] at hc
        exact trans (symm hid_c) hc
      have hL1c := castDiag_cong (Nat.add_zero (n + 1)) rfl hL1
      rw [castDiag_seq (Nat.add_zero (n + 1)) rfl rfl] at hL1c
      exact trans hL1c (trans (seq_cong htop (refl _))
        (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (triple_midSwap_assoc n)))))
    have hstep2 :
        seq (seq (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
                  (midSwapBlock (n + n) n 2 1))
              (castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1)))))
          (castDiag (Nat.add_assoc (n + 1) (n + 1) (n + 1)) (Nat.zero_add (n + 1))
            (par (capN (n + 1)) (idDiag (n + 1)))) ≋
        par (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))
          (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire)) := by
      have hmid_cancel :
          seq (castDiag rfl (Nat.add_assoc (n + 1) (n + 1) (n + 1))
                (par (midSwapBlock n n 1 1) (idDiag (n + 1))))
            (castDiag (Nat.add_assoc (n + 1) (n + 1) (n + 1)) (Nat.zero_add (n + 1))
              (par (capN (n + 1)) (idDiag (n + 1)))) ≋
          castDiag rfl (Nat.zero_add (n + 1))
            (par (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))
              (par (idDiag n) wire)) := by
        rw [seq_castDiag_mid (Nat.add_assoc (n + 1) (n + 1) (n + 1)), castDiag_comp]
        have hc : seq (par (midSwapBlock n n 1 1) (idDiag (n + 1)))
              (castDiag rfl (Nat.zero_add (n + 1)) (par (capN (n + 1)) (idDiag (n + 1)))) =
            castDiag rfl (Nat.zero_add (n + 1))
              (seq (par (midSwapBlock n n 1 1) (idDiag (n + 1)))
                (par (capN (n + 1)) (idDiag (n + 1)))) :=
          (castDiag_seq rfl rfl (Nat.zero_add (n + 1)) _ _).symm
        rw [hc]
        refine castDiag_cong rfl (Nat.zero_add (n + 1)) (trans (interchange _ _ _ _)
          (par_cong ?_ (trans (seq_id_left _) hid)))
        exact trans (seq_cong (refl _) (capN_succ_eq n))
          (trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (midSwapBlock_self n n 1 1) (refl _)) (seq_id_left _)))
      have hnat := symm (midSwapBlock_nat (capN n) (idDiag n) cap wire)
      have hms0 : midSwapBlock 0 n 0 1 ≋
          castDiag rfl (by omega : (0 + n) + (0 + 1) = (0 + 0) + (n + 1))
            (idDiag ((0 + n) + (0 + 1))) := midSwapBlock_zero_c 0 n 1
      have hbot :
          seq (castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2)) rfl
                (midSwapBlock (n + n) n 2 1))
            (castDiag rfl (Nat.zero_add (n + 1))
              (par (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap))
                (par (idDiag n) wire))) ≋
          par (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))
            (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire)) := by
        have hpc : castDiag rfl (by omega : (0 + 0) + (n + 1) = 0 + (n + 1))
              (par (par (capN n) cap) (par (idDiag n) wire)) =
            par (castDiag rfl (by omega : 0 + 0 = 0) (par (capN n) cap)) (par (idDiag n) wire) :=
          castDiag_par (rfl : (n + n) + 2 = (n + n) + 2) (by omega : 0 + 0 = 0)
            (rfl : n + 1 = n + 1) (rfl : n + 1 = n + 1) (par (capN n) cap) (par (idDiag n) wire)
        rw [← hpc, castDiag_comp]
        have h := trans hnat (seq_cong (refl _) hms0)
        rw [seq_castDiag_id_right] at h
        have hc := castDiag_cong (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2))
          (by omega : (0 + 0) + (n + 1) = n + 1) (trans h (castDiag_cong rfl _ (seq_id_right _)))
        rw [castDiag_seq (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2))
          rfl (by omega : (0 + 0) + (n + 1) = n + 1), castDiag_comp] at hc
        have hpc2 : castDiag (by omega : ((n + n) + n) + (2 + 1) = (n + (n + n)) + (1 + 2))
              (by omega : (0 + n) + (0 + 1) = n + 1)
              (par (par (capN n) (idDiag n)) (par cap wire)) =
            par (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))
              (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire)) :=
          castDiag_par (Nat.add_assoc n n n) (Nat.zero_add n)
            (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1)
            (par (capN n) (idDiag n)) (par cap wire)
        rw [hpc2] at hc
        exact hc
      exact trans (seq_assoc _ _ _) (trans (seq_cong (refl _) hmid_cancel) hbot)
    calc seq (castDiag (Nat.add_zero (n + 1)) rfl (par (idDiag (n + 1)) (cupN (n + 1))))
            (castDiag (Nat.add_assoc (n + 1) (n + 1) (n + 1)) (Nat.zero_add (n + 1))
              (par (capN (n + 1)) (idDiag (n + 1))))
        ≋ seq (par (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
                (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup)))
            (par (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))
              (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire))) :=
          trans (seq_cong hstep1 (refl _)) (trans (seq_assoc _ _ _) (seq_cong (refl _) hstep2))
      _ ≋ par (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
                (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n))))
            (seq (castDiag (by omega : 1 + 0 = 1) rfl (par wire cup))
              (castDiag (by omega : 2 + 1 = 1 + 2) (by omega : 0 + 1 = 1) (par cap wire))) :=
          interchange _ _ _ _
      _ ≋ par (idDiag n) wire := par_cong ih snake_right
      _ ≋ idDiag (n + 1) := trans (par_cong (refl _) (symm idDiag_one)) (idDiag_add n 1)

/-! ### Proposition 13 (`prop:mapstate`, `main.tex:436-441`): map/state duality -/

theorem unnameDiag_nameDiag {n m : ℕ} (D : DecZX n m) :
    unnameDiag (nameDiag D) ≋ D := by
  unfold unnameDiag nameDiag
  have h1 : par (seq (cupN n) (par D (idDiag n))) (idDiag n) ≋
      seq (par (cupN n) (idDiag n)) (par (par D (idDiag n)) (idDiag n)) :=
    trans (par_cong (refl _) (symm (seq_id_left (idDiag n)))) (symm (interchange _ _ _ _))
  have h1c := castDiag_cong (Nat.zero_add n) (Nat.add_assoc m n n) h1
  rw [castDiag_seq (Nat.zero_add n) (Nat.add_assoc n n n) (Nat.add_assoc m n n)] at h1c
  have hpa := par_assoc D (idDiag n) (idDiag n)
  have h2 : seq (castDiag (Nat.add_assoc n n n) (Nat.add_assoc m n n)
        (par (par D (idDiag n)) (idDiag n)))
        (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) ≋
      seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) D := by
    have hL : seq (par D (par (idDiag n) (idDiag n)))
          (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) ≋
        castDiag rfl (Nat.add_zero m) (par D (capN n)) := by
      have hc : seq (par D (par (idDiag n) (idDiag n)))
            (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) =
          castDiag rfl (Nat.add_zero m)
            (seq (par D (par (idDiag n) (idDiag n))) (par (idDiag m) (capN n))) :=
        (castDiag_seq rfl rfl (Nat.add_zero m) _ _).symm
      rw [hc]
      exact castDiag_cong rfl (Nat.add_zero m)
        (trans (interchange _ _ _ _)
          (par_cong (seq_id_right D) (trans (seq_cong (idDiag_add n n) (refl _)) (seq_id_left _))))
    have hR : seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) D ≋
        castDiag rfl (Nat.add_zero m) (par D (capN n)) := by
      calc seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n))) D
          ≋ seq (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))
              (castDiag (Nat.add_zero n) (Nat.add_zero m) (par D empty)) :=
            seq_cong (refl _) (symm (par_empty_right D))
        _ = castDiag rfl (Nat.add_zero m) (seq (par (idDiag n) (capN n)) (par D empty)) :=
            (castDiag_seq rfl (Nat.add_zero n) (Nat.add_zero m) _ _).symm
        _ ≋ castDiag rfl (Nat.add_zero m) (par (seq (idDiag n) D) (seq (capN n) empty)) :=
            castDiag_cong rfl (Nat.add_zero m) (interchange _ _ _ _)
        _ ≋ castDiag rfl (Nat.add_zero m) (par D (capN n)) :=
            castDiag_cong rfl (Nat.add_zero m) (par_cong (seq_id_left _) (seq_id_right _))
    exact trans (seq_cong hpa (refl _)) (trans hL (symm hR))
  calc seq (castDiag (Nat.zero_add n) (Nat.add_assoc m n n)
            (par (seq (cupN n) (par D (idDiag n))) (idDiag n)))
          (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n)))
      ≋ seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
          (seq (castDiag (Nat.add_assoc n n n) (Nat.add_assoc m n n)
              (par (par D (idDiag n)) (idDiag n)))
            (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n)))) :=
        trans (seq_cong h1c (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (seq (castDiag (Nat.zero_add n) (Nat.add_assoc n n n) (par (cupN n) (idDiag n)))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN n)))) D :=
        trans (seq_cong (refl _) h2) (symm (seq_assoc _ _ _))
    _ ≋ seq (idDiag n) D := seq_cong (snakeN_left n) (refl D)
    _ ≋ D := seq_id_left D

theorem nameDiag_unnameDiag {n m : ℕ} (S : DecZX 0 (m + n)) :
    nameDiag (unnameDiag S) ≋ S := by
  unfold nameDiag unnameDiag
  have h1 : par (seq (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n)))
          (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n)))) (idDiag n) ≋
      seq (par (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n))) (idDiag n))
        (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n)) :=
    trans (par_cong (refl _) (symm (seq_id_left (idDiag n)))) (symm (interchange _ _ _ _))
  have hbot :
      seq (castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
            (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))))
          (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n)) ≋
      idDiag (m + n) := by
    have hpc : castDiag rfl (by omega : (m + 0) + n = m + n)
          (par (par (idDiag m) (capN n)) (idDiag n)) =
        par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n) :=
      castDiag_par (rfl : m + (n + n) = m + (n + n)) (Nat.add_zero m) (rfl : n = n) (rfl : n = n)
        (par (idDiag m) (capN n)) (idDiag n)
    have ha := par_assoc (idDiag m) (capN n) (idDiag n)
    have hpc2 : castDiag (by omega : m + ((n + n) + n) = m + (n + (n + n)))
          (by omega : m + (0 + n) = m + n) (par (idDiag m) (par (capN n) (idDiag n))) =
        par (idDiag m)
          (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n))) :=
      castDiag_par (rfl : m = m) (rfl : m = m) (Nat.add_assoc n n n) (Nat.zero_add n)
        (idDiag m) (par (capN n) (idDiag n))
    have hB : castDiag (by omega : m + (n + (n + n)) = (m + (n + n)) + n).symm rfl
          (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n)) ≋
        par (idDiag m)
          (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n))) := by
      rw [← hpc, castDiag_comp]
      have h := castDiag_cong (by omega : m + ((n + n) + n) = m + (n + (n + n)))
        (by omega : m + (0 + n) = m + n) ha
      rw [castDiag_comp, hpc2] at h
      exact h
    rw [seq_castDiag_mid (by omega : m + (n + (n + n)) = (m + (n + n)) + n)]
    calc seq (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n))))
            (castDiag (by omega : m + (n + (n + n)) = (m + (n + n)) + n).symm rfl
              (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n)))
        ≋ seq (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n))))
            (par (idDiag m)
              (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))) :=
          seq_cong (refl _) hB
      _ ≋ par (seq (idDiag m) (idDiag m))
            (seq (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))
              (castDiag (Nat.add_assoc n n n) (Nat.zero_add n) (par (capN n) (idDiag n)))) :=
          interchange _ _ _ _
      _ ≋ par (idDiag m) (idDiag n) := par_cong (seq_id_left _) (snakeN_right n)
      _ ≋ idDiag (m + n) := idDiag_add m n
  -- Assemble the full calc without mismatched types:
  have htop' : seq (cupN n)
        (par (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n))) (idDiag n)) ≋
      seq S (castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
        (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n))))) := by
    have hpc : castDiag (by omega : (0 + n) + n = n + n)
          (by omega : ((m + n) + n) + n = (m + (n + n)) + n) (par (par S (idDiag n)) (idDiag n)) =
        par (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n))) (idDiag n) :=
      castDiag_par (Nat.zero_add n) (Nat.add_assoc m n n) (rfl : n = n) (rfl : n = n)
        (par S (idDiag n)) (idDiag n)
    have hS : seq (cupN n)
          (castDiag (by omega : (0 + n) + n = n + n)
            (by omega : ((m + n) + n) + n = (m + (n + n)) + n)
            (par (par S (idDiag n)) (idDiag n))) ≋
        castDiag (Nat.zero_add 0) (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
          (par S (cupN n)) := by
      have ha := par_assoc S (idDiag n) (idDiag n)
      have ha' := castDiag_cong (by omega : 0 + (n + n) = n + n)
        (by omega : (m + n) + (n + n) = (m + (n + n)) + n) ha
      rw [castDiag_comp] at ha'
      have hc : seq (cupN n) (castDiag (by omega : 0 + (n + n) = n + n)
            (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
            (par S (par (idDiag n) (idDiag n)))) ≋
          castDiag (Nat.zero_add 0) (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
            (par S (cupN n)) := by
        calc seq (cupN n) (castDiag (by omega : 0 + (n + n) = n + n)
                (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
                (par S (par (idDiag n) (idDiag n))))
            ≋ seq (castDiag (Nat.zero_add 0) (by omega : 0 + (n + n) = n + n) (par empty (cupN n)))
                (castDiag (by omega : 0 + (n + n) = n + n)
                  (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
                  (par S (par (idDiag n) (idDiag n)))) :=
              seq_cong (symm (par_empty_left (cupN n))) (refl _)
          _ = castDiag (Nat.zero_add 0) (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
                (seq (par empty (cupN n)) (par S (par (idDiag n) (idDiag n)))) :=
              (castDiag_seq (Nat.zero_add 0) (by omega : 0 + (n + n) = n + n)
                (by omega : (m + n) + (n + n) = (m + (n + n)) + n) _ _).symm
          _ ≋ castDiag (Nat.zero_add 0) (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
                (par S (cupN n)) :=
              castDiag_cong _ _ (trans (interchange _ _ _ _)
                (par_cong (seq_id_left S)
                  (trans (seq_cong (refl _) (idDiag_add n n)) (seq_id_right _))))
      exact trans (seq_cong (refl _) ha') hc
    have hfac : castDiag (Nat.zero_add 0) (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
          (par S (cupN n)) ≋
        seq S (castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
          (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n))))) := by
      have hp : par S (cupN n) ≋ seq (par S empty) (par (par (idDiag m) (idDiag n)) (cupN n)) :=
        trans (par_cong (symm (trans (seq_cong (refl S) (idDiag_add m n))
            (seq_id_right S))) (symm (seq_id_left (cupN n))))
          (symm (interchange _ _ _ _))
      have hpc2 := castDiag_cong (Nat.zero_add 0)
        (by omega : (m + n) + (n + n) = (m + (n + n)) + n) hp
      rw [castDiag_seq (Nat.zero_add 0) (Nat.add_zero (m + n))
        (by omega : (m + n) + (n + n) = (m + (n + n)) + n)] at hpc2
      have ha2 := par_assoc (idDiag m) (idDiag n) (cupN n)
      have hpc3 : castDiag (by omega : m + (n + 0) = m + n) rfl
            (par (idDiag m) (par (idDiag n) (cupN n))) =
          par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n))) :=
        castDiag_par (rfl : m = m) (rfl : m = m) (Nat.add_zero n) (rfl : n + (n + n) = n + (n + n))
          (idDiag m) (par (idDiag n) (cupN n))
      have hR : castDiag (Nat.add_zero (m + n))
            (by omega : (m + n) + (n + n) = (m + (n + n)) + n)
            (par (par (idDiag m) (idDiag n)) (cupN n)) ≋
          castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
            (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))) := by
        have h := castDiag_cong (by omega : m + (n + 0) = m + n)
          (by omega : m + (n + (n + n)) = (m + (n + n)) + n) ha2
        rw [castDiag_comp] at h
        have hpc4 : castDiag (by omega : m + (n + 0) = m + n)
              (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
              (par (idDiag m) (par (idDiag n) (cupN n))) =
            castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
              (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))) := by
          rw [← hpc3, castDiag_comp]
        rw [hpc4] at h
        exact h
      exact trans hpc2 (seq_cong (par_empty_right S) hR)
    rw [← hpc]
    exact trans hS hfac
  calc seq (cupN n)
          (par (seq (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n)))
                (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n)))) (idDiag n))
      ≋ seq (seq (cupN n)
            (par (castDiag (Nat.zero_add n) (Nat.add_assoc m n n) (par S (idDiag n))) (idDiag n)))
          (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n)) :=
        trans (seq_cong (refl _) h1) (symm (seq_assoc _ _ _))
    _ ≋ seq S (seq (castDiag rfl (by omega : m + (n + (n + n)) = (m + (n + n)) + n)
              (par (idDiag m) (castDiag (Nat.add_zero n) rfl (par (idDiag n) (cupN n)))))
            (par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN n))) (idDiag n))) :=
        trans (seq_cong htop' (refl _)) (seq_assoc _ _ _)
    _ ≋ seq S (idDiag (m + n)) := seq_cong (refl S) hbot
    _ ≋ S := seq_id_right S

/-- Proposition 13 (`prop:mapstate`, `main.tex:436-441`): map/state duality preserves and reflects
both diagrammatic equivalence (`DiagramEq`) and matrix semantics (`interp`), while preserving
support (`matSupport_eq_vecSupport_nameDiag`). -/
theorem prop_mapstate {n m : ℕ} (D₁ D₂ : DecZX n m) :
    (D₁ ≋ D₂ ↔ nameDiag D₁ ≋ nameDiag D₂) ∧
    (D₁.interp = D₂.interp ↔ (nameDiag D₁).interp = (nameDiag D₂).interp) := by
  constructor
  · constructor
    · intro h
      exact seq_cong (refl (cupN n)) (par_cong h (refl (idDiag n)))
    · intro h
      have hu : unnameDiag (nameDiag D₁) ≋ unnameDiag (nameDiag D₂) :=
        seq_cong (castDiag_cong (Nat.zero_add n) (Nat.add_assoc m n n) (par_cong h (refl _)))
          (refl _)
      exact trans (symm (unnameDiag_nameDiag D₁)) (trans hu (unnameDiag_nameDiag D₂))
  · constructor
    · intro h
      ext w z
      rw [interp_nameDiag, interp_nameDiag, h]
    · intro h
      refine Matrix.ext fun u v ↦ ?_
      have h1 := congr_fun (congr_fun h ((splitBasis m n).symm (u, v))) 0
      rw [interp_nameDiag, interp_nameDiag, Equiv.apply_symm_apply] at h1
      dsimp only at h1
      exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))) h1

/-! ### Compatibility of `nameDiag` with `par`, `seq`, and `cupN`/`capN` blocks -/

theorem cupN_add (a b : ℕ) :
    cupN (a + b) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) (cupN b))) (midSwapBlock a a b b) := by
  induction b with
  | zero =>
    have hms := symm (midSwapBlock_zero_c a a 0)
    have h := seq_cong (refl (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) empty))) hms
    rw [seq_castDiag_id_right] at h
    have heq : castDiag rfl (by omega : (a + a) + (0 + 0) = (a + 0) + (a + 0))
        (seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) empty))
          (idDiag ((a + a) + 0))) ≋ cupN a := by
      have h1 := castDiag_cong rfl (by omega : (a + a) + (0 + 0) = (a + 0) + (a + 0))
        (seq_id_right (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) empty)))
      rw [castDiag_comp] at h1
      exact trans h1 (par_empty_right (cupN a))
    exact trans (symm heq) h
  | succ b ih =>
    have hL : cupN ((a + b) + 1) ≋
        seq (castDiag (by omega : (0 + 0) + 0 = 0) rfl (par (par (cupN a) (cupN b)) cup))
          (seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1)) := by
      have hp : par (cupN (a + b)) cup ≋
          seq (par (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) (cupN b))) cup)
            (par (midSwapBlock a a b b) (idDiag 2)) :=
        trans (par_cong ih (symm (seq_id_right cup))) (symm (interchange _ _ _ _))
      have hpc := castDiag_cong (by omega : 0 + 0 = 0) rfl hp
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hpc
      exact trans (cupN_succ_eq (a + b)) (trans (seq_cong hpc (refl _)) (seq_assoc _ _ _))
    have hR : seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) (cupN (b + 1))))
          (midSwapBlock a a (b + 1) (b + 1)) ≋
        seq (castDiag (by omega : 0 + (0 + 0) = 0) rfl (par (cupN a) (par (cupN b) cup)))
          (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
            (midSwapBlock a a (b + 1) (b + 1))) := by
      have hp : par (cupN a) (cupN (b + 1)) ≋
          seq (par (cupN a) (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN b) cup)))
            (par (idDiag (a + a)) (midSwapBlock b b 1 1)) :=
        trans (par_cong (symm (seq_id_right (cupN a))) (cupN_succ_eq b))
          (symm (interchange _ _ _ _))
      have hpc := castDiag_cong (by omega : 0 + 0 = 0) rfl hp
      rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at hpc
      exact trans (seq_cong hpc (refl _)) (seq_assoc _ _ _)
    have hperm :
        seq (par (midSwapBlock a a b b) (idDiag 2)) (midSwapBlock (a + b) (a + b) 1 1) ≋
        castDiag (Nat.add_assoc (a + a) (b + b) 2).symm rfl
          (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
            (midSwapBlock a a (b + 1) (b + 1))) := by
      let h1 : ((a + a) + (b + b)) + 2 = ((a + b) + (a + b)) + (1 + 1) := by omega
      let h2 : ((a + b) + (a + b)) + (1 + 1) = ((a + b) + 1) + ((a + b) + 1) := by omega
      let h_in : (a + a) + ((b + b) + (1 + 1)) = ((a + a) + (b + b)) + 2 :=
        (Nat.add_assoc (a + a) (b + b) 2).symm
      let hr1 : (a + a) + ((b + b) + (1 + 1)) = (a + a) + ((b + 1) + (b + 1)) := by omega
      let hr2 : (a + a) + ((b + 1) + (b + 1)) = (a + (b + 1)) + (a + (b + 1)) := by omega
      let σ₁ : Equiv.Perm (Fin (((a + a) + (b + b)) + 2)) :=
        sumPerm (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2))
      let σ₂ : Equiv.Perm (Fin (((a + b) + (a + b)) + (1 + 1))) := midSwapPerm (a + b) (a + b) 1 1
      let τ₁ : Equiv.Perm (Fin ((a + a) + ((b + b) + (1 + 1)))) :=
        sumPerm (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1)
      let τ₂ : Equiv.Perm (Fin ((a + a) + ((b + 1) + (b + 1)))) := midSwapPerm a a (b + 1) (b + 1)
      have hL1 : par (midSwapBlock a a b b) (idDiag 2) ≋ castDiag rfl h1 (permDiag σ₁) :=
        trans (par_cong (midSwapBlock_eq_permDiag a a b b) (symm (perm_id 2)))
          (permDiag_par_cast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) (rfl : 2 = 2)
            (midSwapPerm a a b b) (1 : Equiv.Perm (Fin 2)))
      have hR1 : par (idDiag (a + a)) (midSwapBlock b b 1 1) ≋ castDiag rfl hr1 (permDiag τ₁) :=
        trans (par_cong (symm (perm_id (a + a))) (midSwapBlock_eq_permDiag b b 1 1))
          (permDiag_par_cast (rfl : a + a = a + a)
            (by omega : (b + b) + (1 + 1) = (b + 1) + (b + 1))
            (1 : Equiv.Perm (Fin (a + a))) (midSwapPerm b b 1 1))
      have hLHS := trans (seq_cong hL1 (midSwapBlock_eq_permDiag (a + b) (a + b) 1 1))
        (permDiag_seq_cast h1 h2 σ₁ σ₂)
      have hRHS_raw := trans (seq_cong hR1 (midSwapBlock_eq_permDiag a a (b + 1) (b + 1)))
        (permDiag_seq_cast hr1 hr2 τ₁ τ₂)
      have hRHS : castDiag h_in rfl
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1))) ≋
          castDiag rfl (h1.trans h2)
            (permDiag ((finCongr h_in).symm.trans
              ((((finCongr hr1).trans (τ₂.trans (finCongr hr1).symm)) * τ₁).trans
                (finCongr h_in)))) := by
        have hc := castDiag_cong h_in rfl hRHS_raw
        rw [castDiag_comp] at hc
        have hsplit : castDiag h_in (hr1.trans hr2)
              (permDiag (((finCongr hr1).trans (τ₂.trans (finCongr hr1).symm)) * τ₁)) =
            castDiag rfl (h1.trans h2)
              (castDiag h_in h_in
                (permDiag (((finCongr hr1).trans (τ₂.trans (finCongr hr1).symm)) * τ₁))) := by
          rw [castDiag_comp]
        rw [hsplit, castDiag_permDiag_eq] at hc
        exact hc
      have heq :
          ((finCongr h1).trans (σ₂.trans (finCongr h1).symm)) * σ₁ =
          (finCongr h_in).symm.trans
            ((((finCongr hr1).trans (τ₂.trans (finCongr hr1).symm)) * τ₁).trans
              (finCongr h_in)) := by
        ext i
        have hi : i.val < 2 * a + 2 * b + 2 := by have := i.isLt; omega
        simp only [σ₁, σ₂, τ₁, τ₂, Equiv.trans_apply, Equiv.Perm.mul_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, midSwapPerm_apply, sumPerm_val, Equiv.Perm.one_apply]
        grind (splits := 20)
      rw [heq] at hLHS
      exact trans hLHS (symm hRHS)
    have hpa := castDiag_cong (by omega : 0 + (0 + 0) = 0) rfl
      (par_assoc (cupN a) (cupN b) cup)
    rw [castDiag_comp] at hpa
    calc cupN (a + (b + 1))
        ≋ seq (castDiag (by omega : (0 + 0) + 0 = 0) rfl (par (par (cupN a) (cupN b)) cup))
            (castDiag (Nat.add_assoc (a + a) (b + b) 2).symm rfl
              (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
                (midSwapBlock a a (b + 1) (b + 1)))) :=
          trans hL (seq_cong (refl _) hperm)
      _ = seq (castDiag (by omega : (0 + 0) + 0 = 0) (Nat.add_assoc (a + a) (b + b) 2)
              (par (par (cupN a) (cupN b)) cup))
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1))) := by
          rw [← seq_castDiag_mid (Nat.add_assoc (a + a) (b + b) 2), castDiag_comp]
      _ ≋ seq (castDiag (by omega : 0 + (0 + 0) = 0) rfl (par (cupN a) (par (cupN b) cup)))
            (seq (par (idDiag (a + a)) (midSwapBlock b b 1 1))
              (midSwapBlock a a (b + 1) (b + 1))) := seq_cong hpa (refl _)
      _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN a) (cupN (b + 1))))
            (midSwapBlock a a (b + 1) (b + 1)) := symm hR

/-- `nameDiag` of a parallel composition equals the tensor of the names followed by
`midSwapBlock`. -/
theorem nameDiag_par {n₁ m₁ n₂ m₂ : ℕ} (A : DecZX n₁ m₁) (B : DecZX n₂ m₂) :
    nameDiag (par A B) ≋
      seq (castDiag (by omega : 0 + 0 = 0) rfl (par (nameDiag A) (nameDiag B)))
        (midSwapBlock m₁ n₁ m₂ n₂) := by
  unfold nameDiag
  have h1 : par (seq (cupN n₁) (par A (idDiag n₁))) (seq (cupN n₂) (par B (idDiag n₂))) ≋
      seq (par (cupN n₁) (cupN n₂)) (par (par A (idDiag n₁)) (par B (idDiag n₂))) :=
    symm (interchange _ _ _ _)
  have h1c := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
  rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at h1c
  have hnat := midSwapBlock_nat A (idDiag n₁) B (idDiag n₂)
  calc seq (cupN (n₁ + n₂)) (par (par A B) (idDiag (n₁ + n₂)))
      ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n₁) (cupN n₂)))
          (seq (midSwapBlock n₁ n₁ n₂ n₂) (par (par A B) (par (idDiag n₁) (idDiag n₂)))) :=
        trans (seq_cong (cupN_add n₁ n₂) (par_cong (refl _) (symm (idDiag_add n₁ n₂))))
          (seq_assoc _ _ _)
    _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (cupN n₁) (cupN n₂)))
          (seq (par (par A (idDiag n₁)) (par B (idDiag n₂))) (midSwapBlock m₁ n₁ m₂ n₂)) :=
        seq_cong (refl _) (symm hnat)
    _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl
            (par (seq (cupN n₁) (par A (idDiag n₁))) (seq (cupN n₂) (par B (idDiag n₂)))))
          (midSwapBlock m₁ n₁ m₂ n₂) :=
        trans (symm (seq_assoc _ _ _)) (seq_cong (symm h1c) (refl _))

/-- `nameDiag` of a sequential composition `A ; B` equals `(nameDiag B ⊗ nameDiag A)` contracted
in the middle by `capN k`. -/
theorem nameDiag_seq {n k m : ℕ} (A : DecZX n k) (B : DecZX k m) :
    nameDiag (seq A B) ≋
      seq (castDiag (by omega : 0 + 0 = 0) (by omega : (m + k) + (k + n) = (m + (k + k)) + n)
            (par (nameDiag B) (nameDiag A)))
        (castDiag rfl (by omega : (m + 0) + n = m + n)
          (par (par (idDiag m) (capN k)) (idDiag n))) := by
  unfold nameDiag
  have htop :
      castDiag (by omega : 0 + 0 = 0) (by omega : (m + k) + (k + n) = (m + (k + k)) + n)
        (par (seq (cupN k) (par B (idDiag k))) (seq (cupN n) (par A (idDiag n)))) ≋
      seq (seq (cupN n) (par A (idDiag n)))
        (seq (castDiag (Nat.zero_add (k + n)) (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
              (par (cupN k) (idDiag (k + n))))
          (castDiag (by omega : (k + (k + k)) + n = (k + (k + k)) + n) rfl
            (par (par B (idDiag (k + k))) (idDiag n)))) := by
    have hpar_split :
        par (seq (cupN k) (par B (idDiag k))) (seq (cupN n) (par A (idDiag n))) ≋
        seq (par empty (seq (cupN n) (par A (idDiag n))))
          (seq (par (cupN k) (idDiag (k + n)))
            (par (par B (idDiag k)) (par (idDiag k) (idDiag n)))) := by
      have h1 : par (seq (cupN k) (par B (idDiag k))) (seq (cupN n) (par A (idDiag n))) ≋
          seq (par empty (seq (cupN n) (par A (idDiag n))))
            (par (seq (cupN k) (par B (idDiag k))) (idDiag (k + n))) :=
        trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _)))
          (symm (interchange _ _ _ _))
      have h2 : par (seq (cupN k) (par B (idDiag k))) (idDiag (k + n)) ≋
          seq (par (cupN k) (idDiag (k + n)))
            (par (par B (idDiag k)) (par (idDiag k) (idDiag n))) :=
        trans (par_cong (refl _) (trans (symm (seq_id_right _))
            (seq_cong (refl _) (symm (idDiag_add k n)))))
          (symm (interchange _ _ _ _))
      exact trans h1 (seq_cong (refl _) h2)
    have hpa : castDiag (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
          (by omega : (m + k) + (k + n) = (m + (k + k)) + n)
          (par (par B (idDiag k)) (par (idDiag k) (idDiag n))) ≋
        par (par B (idDiag (k + k))) (idDiag n) := by
      have ha1 := par_assoc (par B (idDiag k)) (idDiag k) (idDiag n)
      have ha2 := par_assoc B (idDiag k) (idDiag k)
      have h1 : par (par B (idDiag k)) (par (idDiag k) (idDiag n)) ≋
          castDiag (Nat.add_assoc (k + k) k n) (Nat.add_assoc (m + k) k n)
            (par (par (par B (idDiag k)) (idDiag k)) (idDiag n)) := symm ha1
      have hc := castDiag_cong (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
        (by omega : (m + k) + (k + n) = (m + (k + k)) + n) h1
      rw [castDiag_comp] at hc
      have hpc : castDiag (by omega : ((k + k) + k) + n = (k + (k + k)) + n)
            (by omega : ((m + k) + k) + n = (m + (k + k)) + n)
            (par (par (par B (idDiag k)) (idDiag k)) (idDiag n)) =
          par (castDiag (Nat.add_assoc k k k) (Nat.add_assoc m k k)
              (par (par B (idDiag k)) (idDiag k))) (idDiag n) :=
        castDiag_par (Nat.add_assoc k k k) (Nat.add_assoc m k k) (rfl : n = n) (rfl : n = n)
          (par (par B (idDiag k)) (idDiag k)) (idDiag n)
      rw [hpc] at hc
      exact trans hc (par_cong (trans ha2 (par_cong (refl B) (idDiag_add k k))) (refl _))
    have hc := castDiag_cong (by omega : 0 + 0 = 0)
      (by omega : (m + k) + (k + n) = (m + (k + k)) + n) hpar_split
    rw [castDiag_seq (by omega : 0 + 0 = 0) (Nat.zero_add (k + n))
      (by omega : (m + k) + (k + n) = (m + (k + k)) + n),
      castDiag_seq (Nat.zero_add (k + n)) (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
      (by omega : (m + k) + (k + n) = (m + (k + k)) + n)] at hc
    exact trans hc (seq_cong (par_empty_left _) (seq_cong (refl _) hpa))
  have hmid :
      seq (castDiag (Nat.zero_add (k + n)) (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
            (par (cupN k) (idDiag (k + n))))
        (seq (par (par B (idDiag (k + k))) (idDiag n))
          (castDiag rfl (by omega : (m + 0) + n = m + n)
            (par (par (idDiag m) (capN k)) (idDiag n)))) ≋
      par B (idDiag n) := by
    have hL : castDiag (Nat.zero_add (k + n)) (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
          (par (cupN k) (idDiag (k + n))) ≋
        par (castDiag (Nat.zero_add k) (Nat.add_assoc k k k) (par (cupN k) (idDiag k)))
          (idDiag n) := by
      have ha := symm (par_assoc (cupN k) (idDiag k) (idDiag n))
      have h1 := castDiag_cong (Nat.zero_add (k + n))
        (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
        (trans (par_cong (refl (cupN k)) (symm (idDiag_add k n))) ha)
      rw [castDiag_comp] at h1
      have hpc : castDiag (by omega : (0 + k) + n = k + n)
            (by omega : ((k + k) + k) + n = (k + (k + k)) + n)
            (par (par (cupN k) (idDiag k)) (idDiag n)) =
          par (castDiag (Nat.zero_add k) (Nat.add_assoc k k k) (par (cupN k) (idDiag k)))
            (idDiag n) :=
        castDiag_par (Nat.zero_add k) (Nat.add_assoc k k k) (rfl : n = n) (rfl : n = n)
          (par (cupN k) (idDiag k)) (idDiag n)
      rw [hpc] at h1
      exact h1
    have hR : seq (par (par B (idDiag (k + k))) (idDiag n))
          (castDiag rfl (by omega : (m + 0) + n = m + n)
            (par (par (idDiag m) (capN k)) (idDiag n))) ≋
        par (seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k))) B) (idDiag n) := by
      have hpc : castDiag rfl (by omega : (m + 0) + n = m + n)
            (par (par (idDiag m) (capN k)) (idDiag n)) =
          par (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN k))) (idDiag n) :=
        castDiag_par (rfl : m + (k + k) = m + (k + k)) (Nat.add_zero m) (rfl : n = n)
          (rfl : n = n) (par (idDiag m) (capN k)) (idDiag n)
      rw [hpc]
      have hB : seq (par B (idDiag (k + k)))
            (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN k))) ≋
          seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k))) B := by
        have h1 : seq (par B (idDiag (k + k)))
              (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN k))) ≋
            castDiag rfl (Nat.add_zero m) (par B (capN k)) := by
          have hc : seq (par B (idDiag (k + k)))
                (castDiag rfl (Nat.add_zero m) (par (idDiag m) (capN k))) =
              castDiag rfl (Nat.add_zero m)
                (seq (par B (idDiag (k + k))) (par (idDiag m) (capN k))) :=
            (castDiag_seq rfl rfl (Nat.add_zero m) _ _).symm
          rw [hc]
          exact castDiag_cong rfl (Nat.add_zero m)
            (trans (interchange _ _ _ _) (par_cong (seq_id_right B) (seq_id_left _)))
        have h2 : seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k))) B ≋
            castDiag rfl (Nat.add_zero m) (par B (capN k)) := by
          calc seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k))) B
              ≋ seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k)))
                  (castDiag (Nat.add_zero k) (Nat.add_zero m) (par B empty)) :=
                seq_cong (refl _) (symm (par_empty_right B))
            _ = castDiag rfl (Nat.add_zero m) (seq (par (idDiag k) (capN k)) (par B empty)) :=
                (castDiag_seq rfl (Nat.add_zero k) (Nat.add_zero m) _ _).symm
            _ ≋ castDiag rfl (Nat.add_zero m) (par B (capN k)) :=
                castDiag_cong rfl (Nat.add_zero m)
                  (trans (interchange _ _ _ _) (par_cong (seq_id_left B) (seq_id_right _)))
        exact trans h1 (symm h2)
      exact trans (interchange _ _ _ _) (par_cong hB (seq_id_left _))
    calc seq (castDiag (Nat.zero_add (k + n)) (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
              (par (cupN k) (idDiag (k + n))))
          (seq (par (par B (idDiag (k + k))) (idDiag n))
            (castDiag rfl (by omega : (m + 0) + n = m + n)
              (par (par (idDiag m) (capN k)) (idDiag n))))
        ≋ par (seq (castDiag (Nat.zero_add k) (Nat.add_assoc k k k) (par (cupN k) (idDiag k)))
              (seq (castDiag rfl (Nat.add_zero k) (par (idDiag k) (capN k))) B))
            (seq (idDiag n) (idDiag n)) :=
          trans (seq_cong hL hR) (interchange _ _ _ _)
      _ ≋ par B (idDiag n) :=
          par_cong (trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (snakeN_left k) (refl B)) (seq_id_left B))) (seq_id_left _)
  exact symm (by
    calc seq (castDiag (by omega : 0 + 0 = 0)
              (by omega : (m + k) + (k + n) = (m + (k + k)) + n)
              (par (seq (cupN k) (par B (idDiag k))) (seq (cupN n) (par A (idDiag n)))))
            (castDiag rfl (by omega : (m + 0) + n = m + n)
              (par (par (idDiag m) (capN k)) (idDiag n)))
        ≋ seq (seq (cupN n) (par A (idDiag n)))
            (seq (castDiag (Nat.zero_add (k + n))
                  (by omega : (k + k) + (k + n) = (k + (k + k)) + n)
                  (par (cupN k) (idDiag (k + n))))
              (seq (par (par B (idDiag (k + k))) (idDiag n))
                (castDiag rfl (by omega : (m + 0) + n = m + n)
                  (par (par (idDiag m) (capN k)) (idDiag n))))) :=
          trans (seq_cong htop (refl _))
            (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
      _ ≋ seq (seq (cupN n) (par A (idDiag n))) (par B (idDiag n)) := seq_cong (refl _) hmid
      _ ≋ seq (cupN n) (par (seq A B) (idDiag n)) :=
          trans (seq_assoc _ _ _)
            (seq_cong (refl _) (trans (interchange _ _ _ _) (par_cong (refl _) (seq_id_left _)))))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
