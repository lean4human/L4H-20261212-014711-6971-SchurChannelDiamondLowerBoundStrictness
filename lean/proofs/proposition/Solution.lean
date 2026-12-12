import Target
import Mathlib

open scoped BigOperators ComplexOrder Matrix

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
    sInf {r : ℝ | ∃ P : Matrix ι ι ℂ,
      P.PosSemidef ∧ P * P = Xᴴ * X ∧ r = (Matrix.trace P).re}
  let d : ℕ := 1
  let Mat := Matrix (Fin d) (Fin d) ℂ
  let ChannelAction := Mat → Mat
  let schur (Φ : ChannelAction) : Prop :=
    ∃ C : Mat, C.PosSemidef ∧ (∀ i : Fin d, C i i = 1) ∧
      ∀ X : Mat, Φ X = C ⊙ X
  let mixedUnitary (Ψ : ChannelAction) : Prop :=
    ∃ (m : ℕ) (p : Fin m → ℝ) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ j : Fin m, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ X : Mat, Ψ X = ∑ j, (p j : ℂ) • ((U j : Mat) * X * (U j : Mat)ᴴ)
  let amplify (k : ℕ) (Φ : ChannelAction)
      (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
      Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ :=
    fun i j => (Φ (fun a b => X (a, i.2) (b, j.2))) i.1 j.1
  let diamondDistance (Φ Ψ : ChannelAction) : ℝ :=
    sSup {r : ℝ | ∃ k : ℕ, 0 < k ∧
      ∃ X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ,
        traceNorm X ≤ 1 ∧ r = traceNorm (amplify k Φ X - amplify k Ψ X)}
  let distanceTo (Φ : ChannelAction) (A : Set ChannelAction) : ℝ :=
    sInf ((fun Ψ => diamondDistance Φ Ψ) '' A)
  let Φ : ChannelAction := id
  have schurId : schur Φ := by
    refine ⟨1, Matrix.PosSemidef.one, fun i => Matrix.one_apply_eq i, fun X => ?_⟩
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    change X i i = (1 : Mat) i i * X i i
    rw [Matrix.one_apply_eq, one_mul]
  have unitaryId : mixedUnitary Φ := by
    refine ⟨1, fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · intro j
      simp
    · simp
    · intro X
      simp [Φ]
  have normNonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
      0 ≤ traceNorm X := by
    apply Real.sInf_nonneg
    rintro r ⟨P, hp, _, rfl⟩
    exact (Complex.le_def.mp hp.trace_nonneg).1
  have normZero {ι : Type} [Fintype ι] [DecidableEq ι] :
      traceNorm (0 : Matrix ι ι ℂ) = 0 := by
    apply le_antisymm _ (normNonneg _)
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨P, hp, _, rfl⟩
      exact (Complex.le_def.mp hp.trace_nonneg).1
    · exact ⟨0, Matrix.PosSemidef.zero, by simp, by simp⟩
  have selfZero : diamondDistance Φ Φ = 0 := by
    change sSup _ = 0
    apply le_antisymm
    · apply Real.sSup_le
      · rintro r ⟨k, _, X, _, rfl⟩
        rw [sub_self, normZero]
      · exact le_rfl
    · exact Real.sSup_nonneg (by
        rintro r ⟨k, _, X, _, rfl⟩
        exact normNonneg _)
  have distZero (A : Set ChannelAction) (ha : Φ ∈ A) : distanceTo Φ A = 0 := by
    have nonneg : ∀ r ∈ (fun Ψ => diamondDistance Φ Ψ) '' A, 0 ≤ r := by
      rintro r ⟨Ψ, _, rfl⟩
      apply Real.sSup_nonneg
      rintro t ⟨k, _, X, _, rfl⟩
      exact normNonneg _
    apply le_antisymm
    · apply csInf_le ⟨0, nonneg⟩
      exact ⟨Φ, ha, selfZero⟩
    · exact Real.sInf_nonneg nonneg
  have strict := h 1 (by decide) Φ schurId
  change (1 / 2 : ℝ) * distanceTo Φ {Ψ | schur Ψ ∧ mixedUnitary Ψ} <
    distanceTo Φ {Ψ | mixedUnitary Ψ} at strict
  have both : Φ ∈ {Ψ | schur Ψ ∧ mixedUnitary Ψ} := ⟨schurId, unitaryId⟩
  have mixed : Φ ∈ {Ψ | mixedUnitary Ψ} := unitaryId
  rw [distZero _ both, distZero _ mixed] at strict
  simp at strict
