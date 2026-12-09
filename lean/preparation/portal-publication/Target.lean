import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def BosonicGaussianRenyiViolation.symplecticForm (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (q.2.val : ℝ) - (p.2.val : ℝ) else 0

def BosonicGaussianRenyiViolation.physicalCovariance {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Prop :=
  V.IsSymm ∧ (V.map Complex.ofReal -
    Complex.I • (BosonicGaussianRenyiViolation.symplecticForm n).map
      Complex.ofReal).PosSemidef

def BosonicGaussianRenyiViolation.restrictModes {n : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (X : Finset (Fin n)) :
    Matrix {p : Fin n × Fin 2 // p.1 ∈ X} {p : Fin n × Fin 2 // p.1 ∈ X} ℝ :=
  V.submatrix Subtype.val Subtype.val

noncomputable def BosonicGaussianRenyiViolation.modeEntropy (α ν : ℝ) : ℝ :=
  Real.log (((ν + 1) / 2) ^ α - ((ν - 1) / 2) ^ α) / (α - 1)

noncomputable def BosonicGaussianRenyiViolation.entropy {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ℝ) (V ω : Matrix ι ι ℝ) : ℝ := by
  classical
  let root := CFC.sqrt (V.map Complex.ofReal)
  let M := root * (Complex.I • ω.map Complex.ofReal) * root
  exact if h : M.IsHermitian then
    (1 / 2 : ℝ) * ∑ i, BosonicGaussianRenyiViolation.modeEntropy α |h.eigenvalues i|
  else 0

def wishpool_target_prop : Prop :=
  ∀ α : ℝ, 2 < α →
    ∃ (n : ℕ) (V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
      (A B C : Finset (Fin n)),
      BosonicGaussianRenyiViolation.physicalCovariance V ∧
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Finset.univ ∧
      let S := fun X : Finset (Fin n) =>
        BosonicGaussianRenyiViolation.entropy α
          (BosonicGaussianRenyiViolation.restrictModes V X)
          (BosonicGaussianRenyiViolation.restrictModes
            (BosonicGaussianRenyiViolation.symplecticForm n) X)
      S (A ∪ B) + S (B ∪ C) - S (A ∪ B ∪ C) - S B < 0
