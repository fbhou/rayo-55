import Rayo.Edge.Reference

namespace Rayo.BoundaryProofs
open Rayo Rayo55 Rayo55.Boundary
universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def standard0 : Matrix := ⟨[false,false,false,true],.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (Edge.disj (.neg (.atom ⟨4,3,false⟩)) (.atom ⟨0,1,false⟩))))⟩

theorem standard0_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard0.holds := by
  change Larger (fun x : S => standard0.holds x)
  simpa only [standard0, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T0 (S := S))

def standard1 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (.neg (.atom ⟨1,0,true⟩)))) (Edge.disj (.neg (.atom ⟨4,2,false⟩)) (.atom ⟨3,4,false⟩))⟩

theorem standard1_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard1.holds := by
  change Larger (fun x : S => standard1.holds x)
  simpa only [standard1, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T1 (S := S))

def standard2 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨4,2,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard2_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard2.holds := by
  change Larger (fun x : S => standard2.holds x)
  simpa only [standard2, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T2 (S := S))

def standard3 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard3_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard3.holds := by
  change Larger (fun x : S => standard3.holds x)
  simpa only [standard3, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T3 (S := S))

def standard4 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,1,false⟩)))) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (.atom ⟨3,4,false⟩))⟩

theorem standard4_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard4.holds := by
  change Larger (fun x : S => standard4.holds x)
  simpa only [standard4, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T4 (S := S))

def standard5 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨1,0,false⟩)))) (Edge.disj (.neg (.atom ⟨4,2,false⟩)) (.atom ⟨3,4,false⟩))⟩

theorem standard5_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard5.holds := by
  change Larger (fun x : S => standard5.holds x)
  simpa only [standard5, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T5 (S := S))

def standard6 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨4,2,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard6_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard6.holds := by
  change Larger (fun x : S => standard6.holds x)
  simpa only [standard6, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T6 (S := S))

def standard7 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,1,false⟩)))) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (.atom ⟨3,4,false⟩))⟩

theorem standard7_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard7.holds := by
  change Larger (fun x : S => standard7.holds x)
  simpa only [standard7, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T7 (S := S))

def standard8 : Matrix := ⟨[false,false,false,true],Edge.disj (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨0,1,false⟩)))) (.neg (.atom ⟨4,3,false⟩))⟩

theorem standard8_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard8.holds := by
  change Larger (fun x : S => standard8.holds x)
  simpa only [standard8, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T8 (S := S))

def standard9 : Matrix := ⟨[false,false,true,false],.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (Edge.disj (.neg (.atom ⟨4,3,false⟩)) (.atom ⟨1,2,false⟩))))⟩

theorem standard9_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard9.holds := by
  change Larger (fun x : S => standard9.holds x)
  simpa only [standard9, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T9 (S := S))

def standard10 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,1,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard10_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard10.holds := by
  change Larger (fun x : S => standard10.holds x)
  simpa only [standard10, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T10 (S := S))

def standard11 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨0,3,false⟩)))) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨4,3,false⟩))⟩

theorem standard11_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard11.holds := by
  change Larger (fun x : S => standard11.holds x)
  simpa only [standard11, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T11 (S := S))

def standard12 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.atom ⟨4,1,true⟩)))) (.neg (.atom ⟨2,3,false⟩))⟩

theorem standard12_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard12.holds := by
  change Larger (fun x : S => standard12.holds x)
  simpa only [standard12, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T12 (S := S))

def standard13 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.atom ⟨4,3,false⟩)))) (.neg (.atom ⟨2,3,false⟩))⟩

theorem standard13_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard13.holds := by
  change Larger (fun x : S => standard13.holds x)
  simpa only [standard13, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T13 (S := S))

def standard14 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩))⟩

theorem standard14_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard14.holds := by
  change Larger (fun x : S => standard14.holds x)
  simpa only [standard14, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T14 (S := S))

def standard15 : Matrix := ⟨[false,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.atom ⟨4,0,false⟩)))) (.neg (.atom ⟨2,3,false⟩))⟩

theorem standard15_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard15.holds := by
  change Larger (fun x : S => standard15.holds x)
  simpa only [standard15, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T15 (S := S))

def standard16 : Matrix := ⟨[false,false,true,true],.conj (.neg (.atom ⟨3,1,true⟩)) (.conj (.atom ⟨1,4,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,1,true⟩)) (.neg (.atom ⟨0,4,false⟩)))))⟩

theorem standard16_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard16.holds := by
  change Larger (fun x : S => standard16.holds x)
  simpa only [standard16, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T16 (S := S))

def standard17 : Matrix := ⟨[false,false,true,true],.conj (.neg (.atom ⟨3,1,true⟩)) (.conj (.atom ⟨1,4,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨2,4,false⟩)))))⟩

theorem standard17_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard17.holds := by
  change Larger (fun x : S => standard17.holds x)
  simpa only [standard17, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T17 (S := S))

def standard18 : Matrix := ⟨[false,false,true,true],.conj (.neg (.atom ⟨3,1,true⟩)) (.conj (.atom ⟨1,4,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨0,4,false⟩)))))⟩

theorem standard18_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard18.holds := by
  change Larger (fun x : S => standard18.holds x)
  simpa only [standard18, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T18 (S := S))

def standard19 : Matrix := ⟨[false,false,true,true],.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,4,false⟩)) (.atom ⟨3,1,false⟩))))⟩

theorem standard19_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard19.holds := by
  change Larger (fun x : S => standard19.holds x)
  simpa only [standard19, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T19 (S := S))

def standard20 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (Edge.disj (.neg (.atom ⟨4,3,false⟩)) (.atom ⟨2,4,false⟩))⟩

theorem standard20_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard20.holds := by
  change Larger (fun x : S => standard20.holds x)
  simpa only [standard20, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T20 (S := S))

def standard21 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (Edge.disj (.neg (.atom ⟨4,3,false⟩)) (.atom ⟨2,4,false⟩))⟩

theorem standard21_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard21.holds := by
  change Larger (fun x : S => standard21.holds x)
  simpa only [standard21, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T21 (S := S))

def standard22 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,1,true⟩)) (.neg (.atom ⟨4,3,true⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard22_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard22.holds := by
  change Larger (fun x : S => standard22.holds x)
  simpa only [standard22, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T22 (S := S))

def standard23 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,1,true⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard23_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard23.holds := by
  change Larger (fun x : S => standard23.holds x)
  simpa only [standard23, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T23 (S := S))

def standard24 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,3,true⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard24_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard24.holds := by
  change Larger (fun x : S => standard24.holds x)
  simpa only [standard24, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T24 (S := S))

def standard25 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,1,true⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard25_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard25.holds := by
  change Larger (fun x : S => standard25.holds x)
  simpa only [standard25, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T25 (S := S))

def standard26 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,3,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard26_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard26.holds := by
  change Larger (fun x : S => standard26.holds x)
  simpa only [standard26, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T26 (S := S))

def standard27 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,2,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard27_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard27.holds := by
  change Larger (fun x : S => standard27.holds x)
  simpa only [standard27, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T27 (S := S))

def standard28 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard28_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard28.holds := by
  change Larger (fun x : S => standard28.holds x)
  simpa only [standard28, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T28 (S := S))

def standard29 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard29_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard29.holds := by
  change Larger (fun x : S => standard29.holds x)
  simpa only [standard29, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T29 (S := S))

def standard30 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard30_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard30.holds := by
  change Larger (fun x : S => standard30.holds x)
  simpa only [standard30, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T30 (S := S))

def standard31 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨1,4,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard31_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard31.holds := by
  change Larger (fun x : S => standard31.holds x)
  simpa only [standard31, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T31 (S := S))

def standard32 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨0,4,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard32_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard32.holds := by
  change Larger (fun x : S => standard32.holds x)
  simpa only [standard32, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T32 (S := S))

def standard33 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,3,true⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard33_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard33.holds := by
  change Larger (fun x : S => standard33.holds x)
  simpa only [standard33, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T33 (S := S))

def standard34 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,2,true⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard34_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard34.holds := by
  change Larger (fun x : S => standard34.holds x)
  simpa only [standard34, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T34 (S := S))

def standard35 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,3,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard35_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard35.holds := by
  change Larger (fun x : S => standard35.holds x)
  simpa only [standard35, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T35 (S := S))

def standard36 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,2,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard36_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard36.holds := by
  change Larger (fun x : S => standard36.holds x)
  simpa only [standard36, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T36 (S := S))

def standard37 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard37_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard37.holds := by
  change Larger (fun x : S => standard37.holds x)
  simpa only [standard37, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T37 (S := S))

def standard38 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨2,4,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard38_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard38.holds := by
  change Larger (fun x : S => standard38.holds x)
  simpa only [standard38, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T38 (S := S))

def standard39 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard39_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard39.holds := by
  change Larger (fun x : S => standard39.holds x)
  simpa only [standard39, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T39 (S := S))

def standard40 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard40_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard40.holds := by
  change Larger (fun x : S => standard40.holds x)
  simpa only [standard40, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T40 (S := S))

def standard41 : Matrix := ⟨[false,false,true,true],Edge.disj (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨3,4,false⟩)) (.atom ⟨2,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩))⟩

theorem standard41_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard41.holds := by
  change Larger (fun x : S => standard41.holds x)
  simpa only [standard41, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T41 (S := S))

def standard42 : Matrix := ⟨[false,true,false,false],Edge.disj (.neg (.atom ⟨1,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.atom ⟨2,0,false⟩))))⟩

theorem standard42_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard42.holds := by
  change Larger (fun x : S => standard42.holds x)
  simpa only [standard42, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T42 (S := S))

def standard43 : Matrix := ⟨[false,true,false,false],Edge.disj (.neg (.atom ⟨1,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (Edge.disj (.neg (.atom ⟨4,3,false⟩)) (Edge.disj (.neg (.atom ⟨4,0,false⟩)) (.atom ⟨2,1,false⟩))))⟩

theorem standard43_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard43.holds := by
  change Larger (fun x : S => standard43.holds x)
  simpa only [standard43, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T43 (S := S))

def standard44 : Matrix := ⟨[false,true,false,true],.conj (.atom ⟨4,2,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨0,1,false⟩)) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (.neg (.atom ⟨1,2,false⟩))))⟩

theorem standard44_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard44.holds := by
  change Larger (fun x : S => standard44.holds x)
  simpa only [standard44, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T44 (S := S))

def standard45 : Matrix := ⟨[false,true,true,false],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,4,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,4,false⟩)) (.atom ⟨3,2,false⟩))))⟩

theorem standard45_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard45.holds := by
  change Larger (fun x : S => standard45.holds x)
  simpa only [standard45, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T45 (S := S))

def standard46 : Matrix := ⟨[false,true,true,false],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨1,4,false⟩)) (.neg (.atom ⟨0,1,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard46_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard46.holds := by
  change Larger (fun x : S => standard46.holds x)
  simpa only [standard46, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T46 (S := S))

def standard47 : Matrix := ⟨[false,true,true,false],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard47_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard47.holds := by
  change Larger (fun x : S => standard47.holds x)
  simpa only [standard47, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T47 (S := S))

def standard48 : Matrix := ⟨[false,true,true,true],Edge.disj (.conj (.neg (.atom ⟨4,2,true⟩)) (.conj (.atom ⟨2,1,false⟩) (.atom ⟨1,3,false⟩))) (.conj (.atom ⟨3,0,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard48_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard48.holds := by
  change Larger (fun x : S => standard48.holds x)
  simpa only [standard48, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T48 (S := S))

def standard49 : Matrix := ⟨[false,true,true,true],Edge.disj (.conj (.neg (.atom ⟨4,2,true⟩)) (.conj (.atom ⟨2,1,false⟩) (.atom ⟨1,3,false⟩))) (.conj (.atom ⟨3,4,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard49_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard49.holds := by
  change Larger (fun x : S => standard49.holds x)
  simpa only [standard49, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T49 (S := S))

def standard50 : Matrix := ⟨[false,true,true,true],Edge.disj (.conj (.neg (.atom ⟨4,2,false⟩)) (.conj (.atom ⟨2,1,false⟩) (.atom ⟨1,3,false⟩))) (.conj (.atom ⟨3,0,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard50_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard50.holds := by
  change Larger (fun x : S => standard50.holds x)
  simpa only [standard50, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T50 (S := S))

def standard51 : Matrix := ⟨[false,true,true,true],Edge.disj (.conj (.neg (.atom ⟨4,2,false⟩)) (.conj (.atom ⟨2,1,false⟩) (.atom ⟨1,3,false⟩))) (.conj (.atom ⟨3,4,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard51_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard51.holds := by
  change Larger (fun x : S => standard51.holds x)
  simpa only [standard51, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T51 (S := S))

def standard52 : Matrix := ⟨[false,true,true,true],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨0,4,false⟩))))) (.atom ⟨3,4,false⟩)⟩

theorem standard52_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard52.holds := by
  change Larger (fun x : S => standard52.holds x)
  simpa only [standard52, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T52 (S := S))

def standard53 : Matrix := ⟨[true,false,false,true],.conj (.neg (.atom ⟨2,0,true⟩)) (.conj (.atom ⟨3,0,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨3,4,false⟩)) (.neg (.atom ⟨1,0,true⟩)))))⟩

theorem standard53_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard53.holds := by
  change Larger (fun x : S => standard53.holds x)
  simpa only [standard53, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T53 (S := S))

def standard54 : Matrix := ⟨[true,false,false,true],.conj (.neg (.atom ⟨2,0,true⟩)) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (.neg (.atom ⟨1,0,false⟩)))))⟩

theorem standard54_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard54.holds := by
  change Larger (fun x : S => standard54.holds x)
  simpa only [standard54, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T54 (S := S))

def standard55 : Matrix := ⟨[true,false,false,true],.conj (.neg (.atom ⟨2,0,true⟩)) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (.neg (.atom ⟨0,1,false⟩)))))⟩

theorem standard55_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard55.holds := by
  change Larger (fun x : S => standard55.holds x)
  simpa only [standard55, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T55 (S := S))

def standard56 : Matrix := ⟨[true,false,false,true],.conj (.neg (.atom ⟨2,0,true⟩)) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨4,1,false⟩)))))⟩

theorem standard56_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard56.holds := by
  change Larger (fun x : S => standard56.holds x)
  simpa only [standard56, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T56 (S := S))

def standard57 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,4,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard57_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard57.holds := by
  change Larger (fun x : S => standard57.holds x)
  simpa only [standard57, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T57 (S := S))

def standard58 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard58_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard58.holds := by
  change Larger (fun x : S => standard58.holds x)
  simpa only [standard58, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T58 (S := S))

def standard59 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard59_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard59.holds := by
  change Larger (fun x : S => standard59.holds x)
  simpa only [standard59, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T59 (S := S))

def standard60 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard60_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard60.holds := by
  change Larger (fun x : S => standard60.holds x)
  simpa only [standard60, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T60 (S := S))

def standard61 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard61_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard61.holds := by
  change Larger (fun x : S => standard61.holds x)
  simpa only [standard61, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T61 (S := S))

def standard62 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.atom ⟨2,1,false⟩))))⟩

theorem standard62_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard62.holds := by
  change Larger (fun x : S => standard62.holds x)
  simpa only [standard62, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T62 (S := S))

def standard63 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard63_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard63.holds := by
  change Larger (fun x : S => standard63.holds x)
  simpa only [standard63, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T63 (S := S))

def standard64 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.atom ⟨2,4,false⟩))))⟩

theorem standard64_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard64.holds := by
  change Larger (fun x : S => standard64.holds x)
  simpa only [standard64, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T64 (S := S))

def standard65 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard65_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard65.holds := by
  change Larger (fun x : S => standard65.holds x)
  simpa only [standard65, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T65 (S := S))

def standard66 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨0,4,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨4,1,false⟩))))⟩

theorem standard66_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard66.holds := by
  change Larger (fun x : S => standard66.holds x)
  simpa only [standard66, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T66 (S := S))

def standard67 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨2,4,false⟩) (.atom ⟨4,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard67_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard67.holds := by
  change Larger (fun x : S => standard67.holds x)
  simpa only [standard67, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T67 (S := S))

def standard68 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,2,true⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard68_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard68.holds := by
  change Larger (fun x : S => standard68.holds x)
  simpa only [standard68, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T68 (S := S))

def standard69 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard69_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard69.holds := by
  change Larger (fun x : S => standard69.holds x)
  simpa only [standard69, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T69 (S := S))

def standard70 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard70_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard70.holds := by
  change Larger (fun x : S => standard70.holds x)
  simpa only [standard70, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T70 (S := S))

def standard71 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard71_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard71.holds := by
  change Larger (fun x : S => standard71.holds x)
  simpa only [standard71, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T71 (S := S))

def standard72 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard72_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard72.holds := by
  change Larger (fun x : S => standard72.holds x)
  simpa only [standard72, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T72 (S := S))

def standard73 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,1,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard73_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard73.holds := by
  change Larger (fun x : S => standard73.holds x)
  simpa only [standard73, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T73 (S := S))

def standard74 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard74_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard74.holds := by
  change Larger (fun x : S => standard74.holds x)
  simpa only [standard74, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T74 (S := S))

def standard75 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard75_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard75.holds := by
  change Larger (fun x : S => standard75.holds x)
  simpa only [standard75, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T75 (S := S))

def standard76 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,4,false⟩) (.atom ⟨4,2,true⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard76_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard76.holds := by
  change Larger (fun x : S => standard76.holds x)
  simpa only [standard76, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T76 (S := S))

def standard77 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨0,4,false⟩) (.atom ⟨4,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))⟩

theorem standard77_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard77.holds := by
  change Larger (fun x : S => standard77.holds x)
  simpa only [standard77, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T77 (S := S))

def standard78 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨1,3,false⟩)) (Edge.disj (.neg (.atom ⟨4,2,false⟩)) (.atom ⟨0,1,false⟩))))⟩

theorem standard78_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard78.holds := by
  change Larger (fun x : S => standard78.holds x)
  simpa only [standard78, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T78 (S := S))

def standard79 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,1,true⟩))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard79_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard79.holds := by
  change Larger (fun x : S => standard79.holds x)
  simpa only [standard79, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T79 (S := S))

def standard80 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (Edge.disj (.neg (.atom ⟨2,0,true⟩)) (.neg (.atom ⟨4,1,false⟩))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard80_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard80.holds := by
  change Larger (fun x : S => standard80.holds x)
  simpa only [standard80, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T80 (S := S))

def standard81 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard81_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard81.holds := by
  change Larger (fun x : S => standard81.holds x)
  simpa only [standard81, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T81 (S := S))

def standard82 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.neg (.atom ⟨2,0,true⟩)) (.atom ⟨0,1,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨1,3,false⟩)))⟩

theorem standard82_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard82.holds := by
  change Larger (fun x : S => standard82.holds x)
  simpa only [standard82, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T82 (S := S))

def standard83 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨1,3,false⟩)))) (.atom ⟨2,3,false⟩))⟩

theorem standard83_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard83.holds := by
  change Larger (fun x : S => standard83.holds x)
  simpa only [standard83, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T83 (S := S))

def standard84 : Matrix := ⟨[true,false,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨0,3,false⟩)))) (.atom ⟨2,3,false⟩))⟩

theorem standard84_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard84.holds := by
  change Larger (fun x : S => standard84.holds x)
  simpa only [standard84, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T84 (S := S))

def standard85 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.neg (.atom ⟨2,0,true⟩)) (.conj (.neg (.atom ⟨1,0,false⟩)) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,0,false⟩)))) (.neg (.atom ⟨4,1,false⟩))⟩

theorem standard85_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard85.holds := by
  change Larger (fun x : S => standard85.holds x)
  simpa only [standard85, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T85 (S := S))

def standard86 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard86_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard86.holds := by
  change Larger (fun x : S => standard86.holds x)
  simpa only [standard86, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T86 (S := S))

def standard87 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨0,3,false⟩))))⟩

theorem standard87_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard87.holds := by
  change Larger (fun x : S => standard87.holds x)
  simpa only [standard87, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T87 (S := S))

def standard88 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.atom ⟨0,2,false⟩)) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard88_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard88.holds := by
  change Larger (fun x : S => standard88.holds x)
  simpa only [standard88, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T88 (S := S))

def standard89 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))) (.atom ⟨4,2,true⟩)⟩

theorem standard89_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard89.holds := by
  change Larger (fun x : S => standard89.holds x)
  simpa only [standard89, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T89 (S := S))

def standard90 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨0,4,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))) (.atom ⟨4,2,false⟩)⟩

theorem standard90_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard90.holds := by
  change Larger (fun x : S => standard90.holds x)
  simpa only [standard90, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T90 (S := S))

def standard91 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨1,0,false⟩))))) (.atom ⟨2,1,false⟩)⟩

theorem standard91_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard91.holds := by
  change Larger (fun x : S => standard91.holds x)
  simpa only [standard91, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T91 (S := S))

def standard92 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))) (.atom ⟨2,4,false⟩)⟩

theorem standard92_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard92.holds := by
  change Larger (fun x : S => standard92.holds x)
  simpa only [standard92, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T92 (S := S))

def standard93 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,1,false⟩))))) (.atom ⟨4,2,true⟩)⟩

theorem standard93_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard93.holds := by
  change Larger (fun x : S => standard93.holds x)
  simpa only [standard93, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T93 (S := S))

def standard94 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨0,2,false⟩)))) (.neg (.atom ⟨1,2,false⟩))⟩

theorem standard94_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard94.holds := by
  change Larger (fun x : S => standard94.holds x)
  simpa only [standard94, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T94 (S := S))

def standard95 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨1,3,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard95_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard95.holds := by
  change Larger (fun x : S => standard95.holds x)
  simpa only [standard95, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T95 (S := S))

def standard96 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨1,0,true⟩)) (.neg (.atom ⟨0,3,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard96_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard96.holds := by
  change Larger (fun x : S => standard96.holds x)
  simpa only [standard96, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T96 (S := S))

def standard97 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard97_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard97.holds := by
  change Larger (fun x : S => standard97.holds x)
  simpa only [standard97, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T97 (S := S))

def standard98 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,4,false⟩)⟩

theorem standard98_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard98.holds := by
  change Larger (fun x : S => standard98.holds x)
  simpa only [standard98, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T98 (S := S))

def standard99 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard99_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard99.holds := by
  change Larger (fun x : S => standard99.holds x)
  simpa only [standard99, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T99 (S := S))

def standard100 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨2,1,false⟩)))) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard100_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard100.holds := by
  change Larger (fun x : S => standard100.holds x)
  simpa only [standard100, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T100 (S := S))

def standard101 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨2,1,false⟩)))) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.atom ⟨2,4,false⟩))⟩

theorem standard101_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard101.holds := by
  change Larger (fun x : S => standard101.holds x)
  simpa only [standard101, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T101 (S := S))

def standard102 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,1,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard102_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard102.holds := by
  change Larger (fun x : S => standard102.holds x)
  simpa only [standard102, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T102 (S := S))

def standard103 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,1,false⟩))))) (.atom ⟨2,4,false⟩)⟩

theorem standard103_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard103.holds := by
  change Larger (fun x : S => standard103.holds x)
  simpa only [standard103, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T103 (S := S))

def standard104 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨4,1,false⟩)))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard104_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard104.holds := by
  change Larger (fun x : S => standard104.holds x)
  simpa only [standard104, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T104 (S := S))

def standard105 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨4,1,false⟩)))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,4,false⟩))⟩

theorem standard105_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard105.holds := by
  change Larger (fun x : S => standard105.holds x)
  simpa only [standard105, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T105 (S := S))

def standard106 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard106_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard106.holds := by
  change Larger (fun x : S => standard106.holds x)
  simpa only [standard106, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T106 (S := S))

def standard107 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard107_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard107.holds := by
  change Larger (fun x : S => standard107.holds x)
  simpa only [standard107, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T107 (S := S))

def standard108 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard108_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard108.holds := by
  change Larger (fun x : S => standard108.holds x)
  simpa only [standard108, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T108 (S := S))

def standard109 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard109_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard109.holds := by
  change Larger (fun x : S => standard109.holds x)
  simpa only [standard109, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T109 (S := S))

def standard110 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨3,1,false⟩)) (.atom ⟨2,1,false⟩))⟩

theorem standard110_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard110.holds := by
  change Larger (fun x : S => standard110.holds x)
  simpa only [standard110, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T110 (S := S))

def standard111 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard111_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard111.holds := by
  change Larger (fun x : S => standard111.holds x)
  simpa only [standard111, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T111 (S := S))

def standard112 : Matrix := ⟨[true,false,false,true],Edge.disj (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.neg (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨4,0,false⟩)))) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,3,false⟩))⟩

theorem standard112_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard112.holds := by
  change Larger (fun x : S => standard112.holds x)
  simpa only [standard112, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T112 (S := S))

def standard113 : Matrix := ⟨[true,false,true,false],.conj (.neg (.atom ⟨2,1,true⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨0,3,false⟩)))))⟩

theorem standard113_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard113.holds := by
  change Larger (fun x : S => standard113.holds x)
  simpa only [standard113, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T113 (S := S))

def standard114 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨3,4,false⟩) (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,4,false⟩)) (.atom ⟨2,1,false⟩))))⟩

theorem standard114_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard114.holds := by
  change Larger (fun x : S => standard114.holds x)
  simpa only [standard114, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T114 (S := S))

def standard115 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨3,4,false⟩) (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨2,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,4,false⟩)) (.atom ⟨2,1,false⟩))))⟩

theorem standard115_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard115.holds := by
  change Larger (fun x : S => standard115.holds x)
  simpa only [standard115, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T115 (S := S))

def standard116 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨1,4,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,4,false⟩)) (.atom ⟨2,1,false⟩))))⟩

theorem standard116_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard116.holds := by
  change Larger (fun x : S => standard116.holds x)
  simpa only [standard116, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T116 (S := S))

def standard117 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨1,2,false⟩))))⟩

theorem standard117_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard117.holds := by
  change Larger (fun x : S => standard117.holds x)
  simpa only [standard117, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T117 (S := S))

def standard118 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨4,0,false⟩))))⟩

theorem standard118_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard118.holds := by
  change Larger (fun x : S => standard118.holds x)
  simpa only [standard118, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T118 (S := S))

def standard119 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨4,2,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,3,false⟩))))⟩

theorem standard119_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard119.holds := by
  change Larger (fun x : S => standard119.holds x)
  simpa only [standard119, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T119 (S := S))

def standard120 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨4,0,false⟩)) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.neg (.atom ⟨0,3,false⟩))))⟩

theorem standard120_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard120.holds := by
  change Larger (fun x : S => standard120.holds x)
  simpa only [standard120, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T120 (S := S))

def standard121 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨4,2,false⟩) (.atom ⟨4,1,false⟩)) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard121_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard121.holds := by
  change Larger (fun x : S => standard121.holds x)
  simpa only [standard121, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T121 (S := S))

def standard122 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨4,1,false⟩) (.atom ⟨4,0,false⟩)) (Edge.disj (.neg (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard122_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard122.holds := by
  change Larger (fun x : S => standard122.holds x)
  simpa only [standard122, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T122 (S := S))

def standard123 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨3,2,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (Edge.disj (.neg (.atom ⟨4,0,false⟩)) (.atom ⟨1,2,false⟩))))⟩

theorem standard123_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard123.holds := by
  change Larger (fun x : S => standard123.holds x)
  simpa only [standard123, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T123 (S := S))

def standard124 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (Edge.disj (.neg (.atom ⟨4,0,false⟩)) (.atom ⟨3,2,false⟩))))⟩

theorem standard124_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard124.holds := by
  change Larger (fun x : S => standard124.holds x)
  simpa only [standard124, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T124 (S := S))

def standard125 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨4,1,true⟩)))) (.atom ⟨2,3,false⟩))⟩

theorem standard125_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard125.holds := by
  change Larger (fun x : S => standard125.holds x)
  simpa only [standard125, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T125 (S := S))

def standard126 : Matrix := ⟨[true,false,true,false],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,1,true⟩)))) (.atom ⟨2,3,false⟩))⟩

theorem standard126_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard126.holds := by
  change Larger (fun x : S => standard126.holds x)
  simpa only [standard126, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T126 (S := S))

def standard127 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨3,1,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (Edge.disj (.neg (.atom ⟨4,0,false⟩)) (.atom ⟨1,2,false⟩)))) (.neg (.atom ⟨3,2,false⟩))⟩

theorem standard127_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard127.holds := by
  change Larger (fun x : S => standard127.holds x)
  simpa only [standard127, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T127 (S := S))

def standard128 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨4,1,true⟩))))⟩

theorem standard128_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard128.holds := by
  change Larger (fun x : S => standard128.holds x)
  simpa only [standard128, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T128 (S := S))

def standard129 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,1,true⟩))))⟩

theorem standard129_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard129.holds := by
  change Larger (fun x : S => standard129.holds x)
  simpa only [standard129, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T129 (S := S))

def standard130 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨1,3,false⟩) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨3,2,false⟩)⟩

theorem standard130_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard130.holds := by
  change Larger (fun x : S => standard130.holds x)
  simpa only [standard130, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T130 (S := S))

def standard131 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨1,2,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨4,1,true⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard131_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard131.holds := by
  change Larger (fun x : S => standard131.holds x)
  simpa only [standard131, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T131 (S := S))

def standard132 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨1,2,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨4,1,true⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard132_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard132.holds := by
  change Larger (fun x : S => standard132.holds x)
  simpa only [standard132, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T132 (S := S))

def standard133 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨4,2,false⟩))⟩

theorem standard133_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard133.holds := by
  change Larger (fun x : S => standard133.holds x)
  simpa only [standard133, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T133 (S := S))

def standard134 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨1,2,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (Edge.disj (.neg (.atom ⟨4,0,false⟩)) (.atom ⟨3,1,false⟩)))) (.neg (.atom ⟨3,2,false⟩))⟩

theorem standard134_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard134.holds := by
  change Larger (fun x : S => standard134.holds x)
  simpa only [standard134, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T134 (S := S))

def standard135 : Matrix := ⟨[true,false,true,false],Edge.disj (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨1,2,false⟩)))) (.neg (.atom ⟨4,2,false⟩))⟩

theorem standard135_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard135.holds := by
  change Larger (fun x : S => standard135.holds x)
  simpa only [standard135, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T135 (S := S))

def standard136 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,true⟩)) (.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))))⟩

theorem standard136_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard136.holds := by
  change Larger (fun x : S => standard136.holds x)
  simpa only [standard136, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T136 (S := S))

def standard137 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,true⟩)) (.conj (.neg (.atom ⟨4,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))))⟩

theorem standard137_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard137.holds := by
  change Larger (fun x : S => standard137.holds x)
  simpa only [standard137, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T137 (S := S))

def standard138 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,true⟩)) (.conj (.neg (.atom ⟨4,0,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩))))⟩

theorem standard138_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard138.holds := by
  change Larger (fun x : S => standard138.holds x)
  simpa only [standard138, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T138 (S := S))

def standard139 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.neg (.atom ⟨0,3,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))))⟩

theorem standard139_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard139.holds := by
  change Larger (fun x : S => standard139.holds x)
  simpa only [standard139, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T139 (S := S))

def standard140 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.neg (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))))⟩

theorem standard140_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard140.holds := by
  change Larger (fun x : S => standard140.holds x)
  simpa only [standard140, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T140 (S := S))

def standard141 : Matrix := ⟨[true,false,true,true],.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.neg (.atom ⟨4,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))))⟩

theorem standard141_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard141.holds := by
  change Larger (fun x : S => standard141.holds x)
  simpa only [standard141, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T141 (S := S))

def standard142 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨0,3,false⟩))))⟩

theorem standard142_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard142.holds := by
  change Larger (fun x : S => standard142.holds x)
  simpa only [standard142, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T142 (S := S))

def standard143 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨1,0,false⟩))))⟩

theorem standard143_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard143.holds := by
  change Larger (fun x : S => standard143.holds x)
  simpa only [standard143, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T143 (S := S))

def standard144 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨1,0,false⟩))))⟩

theorem standard144_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard144.holds := by
  change Larger (fun x : S => standard144.holds x)
  simpa only [standard144, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T144 (S := S))

def standard145 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨1,0,false⟩))))⟩

theorem standard145_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard145.holds := by
  change Larger (fun x : S => standard145.holds x)
  simpa only [standard145, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T145 (S := S))

def standard146 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,true⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard146_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard146.holds := by
  change Larger (fun x : S => standard146.holds x)
  simpa only [standard146, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T146 (S := S))

def standard147 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,3,false⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard147_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard147.holds := by
  change Larger (fun x : S => standard147.holds x)
  simpa only [standard147, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T147 (S := S))

def standard148 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,3,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard148_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard148.holds := by
  change Larger (fun x : S => standard148.holds x)
  simpa only [standard148, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T148 (S := S))

def standard149 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard149_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard149.holds := by
  change Larger (fun x : S => standard149.holds x)
  simpa only [standard149, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T149 (S := S))

def standard150 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,0,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard150_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard150.holds := by
  change Larger (fun x : S => standard150.holds x)
  simpa only [standard150, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T150 (S := S))

def standard151 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨1,3,false⟩) (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard151_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard151.holds := by
  change Larger (fun x : S => standard151.holds x)
  simpa only [standard151, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T151 (S := S))

def standard152 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard152_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard152.holds := by
  change Larger (fun x : S => standard152.holds x)
  simpa only [standard152, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T152 (S := S))

def standard153 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard153_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard153.holds := by
  change Larger (fun x : S => standard153.holds x)
  simpa only [standard153, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T153 (S := S))

def standard154 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,2,true⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard154_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard154.holds := by
  change Larger (fun x : S => standard154.holds x)
  simpa only [standard154, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T154 (S := S))

def standard155 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨3,2,false⟩))))⟩

theorem standard155_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard155.holds := by
  change Larger (fun x : S => standard155.holds x)
  simpa only [standard155, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T155 (S := S))

def standard156 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨2,0,false⟩))))⟩

theorem standard156_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard156.holds := by
  change Larger (fun x : S => standard156.holds x)
  simpa only [standard156, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T156 (S := S))

def standard157 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨3,2,false⟩))))⟩

theorem standard157_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard157.holds := by
  change Larger (fun x : S => standard157.holds x)
  simpa only [standard157, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T157 (S := S))

def standard158 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨2,0,false⟩))))⟩

theorem standard158_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard158.holds := by
  change Larger (fun x : S => standard158.holds x)
  simpa only [standard158, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T158 (S := S))

def standard159 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨2,4,false⟩))))⟩

theorem standard159_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard159.holds := by
  change Larger (fun x : S => standard159.holds x)
  simpa only [standard159, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T159 (S := S))

def standard160 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard160_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard160.holds := by
  change Larger (fun x : S => standard160.holds x)
  simpa only [standard160, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T160 (S := S))

def standard161 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨2,1,false⟩)) (.atom ⟨4,2,true⟩))))⟩

theorem standard161_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard161.holds := by
  change Larger (fun x : S => standard161.holds x)
  simpa only [standard161, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T161 (S := S))

def standard162 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨3,2,false⟩))))⟩

theorem standard162_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard162.holds := by
  change Larger (fun x : S => standard162.holds x)
  simpa only [standard162, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T162 (S := S))

def standard163 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.conj (.atom ⟨4,0,false⟩) (Edge.disj (.neg (.atom ⟨0,2,false⟩)) (.atom ⟨4,2,false⟩))))⟩

theorem standard163_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard163.holds := by
  change Larger (fun x : S => standard163.holds x)
  simpa only [standard163, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T163 (S := S))

def standard164 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,1,true⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard164_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard164.holds := by
  change Larger (fun x : S => standard164.holds x)
  simpa only [standard164, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T164 (S := S))

def standard165 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,0,true⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard165_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard165.holds := by
  change Larger (fun x : S => standard165.holds x)
  simpa only [standard165, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T165 (S := S))

def standard166 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,3,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard166_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard166.holds := by
  change Larger (fun x : S => standard166.holds x)
  simpa only [standard166, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T166 (S := S))

def standard167 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard167_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard167.holds := by
  change Larger (fun x : S => standard167.holds x)
  simpa only [standard167, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T167 (S := S))

def standard168 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard168_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard168.holds := by
  change Larger (fun x : S => standard168.holds x)
  simpa only [standard168, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T168 (S := S))

def standard169 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,0,false⟩)) (.neg (.atom ⟨0,2,false⟩))))⟩

theorem standard169_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard169.holds := by
  change Larger (fun x : S => standard169.holds x)
  simpa only [standard169, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T169 (S := S))

def standard170 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.atom ⟨4,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard170_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard170.holds := by
  change Larger (fun x : S => standard170.holds x)
  simpa only [standard170, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T170 (S := S))

def standard171 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard171_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard171.holds := by
  change Larger (fun x : S => standard171.holds x)
  simpa only [standard171, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T171 (S := S))

def standard172 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,4,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.neg (.atom ⟨1,2,false⟩)) (.atom ⟨0,2,false⟩))))⟩

theorem standard172_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard172.holds := by
  change Larger (fun x : S => standard172.holds x)
  simpa only [standard172, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T172 (S := S))

def standard173 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨0,2,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard173_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard173.holds := by
  change Larger (fun x : S => standard173.holds x)
  simpa only [standard173, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T173 (S := S))

def standard174 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard174_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard174.holds := by
  change Larger (fun x : S => standard174.holds x)
  simpa only [standard174, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T174 (S := S))

def standard175 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.atom ⟨0,1,false⟩)) (.neg (.atom ⟨2,3,false⟩))))⟩

theorem standard175_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard175.holds := by
  change Larger (fun x : S => standard175.holds x)
  simpa only [standard175, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T175 (S := S))

def standard176 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨0,4,false⟩)) (.neg (.atom ⟨1,2,false⟩))))⟩

theorem standard176_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard176.holds := by
  change Larger (fun x : S => standard176.holds x)
  simpa only [standard176, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T176 (S := S))

def standard177 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,2,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard177_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard177.holds := by
  change Larger (fun x : S => standard177.holds x)
  simpa only [standard177, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T177 (S := S))

def standard178 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard178_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard178.holds := by
  change Larger (fun x : S => standard178.holds x)
  simpa only [standard178, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T178 (S := S))

def standard179 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨1,0,true⟩) (.atom ⟨4,2,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard179_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard179.holds := by
  change Larger (fun x : S => standard179.holds x)
  simpa only [standard179, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T179 (S := S))

def standard180 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,3,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard180_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard180.holds := by
  change Larger (fun x : S => standard180.holds x)
  simpa only [standard180, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T180 (S := S))

def standard181 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,2,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard181_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard181.holds := by
  change Larger (fun x : S => standard181.holds x)
  simpa only [standard181, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T181 (S := S))

def standard182 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,1,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard182_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard182.holds := by
  change Larger (fun x : S => standard182.holds x)
  simpa only [standard182, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T182 (S := S))

def standard183 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨1,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard183_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard183.holds := by
  change Larger (fun x : S => standard183.holds x)
  simpa only [standard183, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T183 (S := S))

def standard184 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.atom ⟨2,3,false⟩))⟩

theorem standard184_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard184.holds := by
  change Larger (fun x : S => standard184.holds x)
  simpa only [standard184, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T184 (S := S))

def standard185 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.atom ⟨2,4,false⟩))⟩

theorem standard185_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard185.holds := by
  change Larger (fun x : S => standard185.holds x)
  simpa only [standard185, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T185 (S := S))

def standard186 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩))) (.atom ⟨3,2,false⟩))⟩

theorem standard186_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard186.holds := by
  change Larger (fun x : S => standard186.holds x)
  simpa only [standard186, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T186 (S := S))

def standard187 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.atom ⟨2,3,false⟩))⟩

theorem standard187_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard187.holds := by
  change Larger (fun x : S => standard187.holds x)
  simpa only [standard187, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T187 (S := S))

def standard188 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩))⟩

theorem standard188_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard188.holds := by
  change Larger (fun x : S => standard188.holds x)
  simpa only [standard188, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T188 (S := S))

def standard189 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨2,4,false⟩) (.atom ⟨4,3,false⟩))⟩

theorem standard189_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard189.holds := by
  change Larger (fun x : S => standard189.holds x)
  simpa only [standard189, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T189 (S := S))

def standard190 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩)))) (.atom ⟨2,3,false⟩)⟩

theorem standard190_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard190.holds := by
  change Larger (fun x : S => standard190.holds x)
  simpa only [standard190, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T190 (S := S))

def standard191 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨3,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩)))) (.atom ⟨2,4,false⟩)⟩

theorem standard191_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard191.holds := by
  change Larger (fun x : S => standard191.holds x)
  simpa only [standard191, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T191 (S := S))

def standard192 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨1,3,false⟩)) (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,2,false⟩)))⟩

theorem standard192_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard192.holds := by
  change Larger (fun x : S => standard192.holds x)
  simpa only [standard192, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T192 (S := S))

def standard193 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,3,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.atom ⟨4,1,false⟩))) (.conj (.atom ⟨2,0,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard193_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard193.holds := by
  change Larger (fun x : S => standard193.holds x)
  simpa only [standard193, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T193 (S := S))

def standard194 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,3,false⟩) (.atom ⟨0,2,false⟩)))⟩

theorem standard194_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard194.holds := by
  change Larger (fun x : S => standard194.holds x)
  simpa only [standard194, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T194 (S := S))

def standard195 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,3,false⟩)) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)))⟩

theorem standard195_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard195.holds := by
  change Larger (fun x : S => standard195.holds x)
  simpa only [standard195, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T195 (S := S))

def standard196 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩)))) (.atom ⟨3,2,true⟩)⟩

theorem standard196_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard196.holds := by
  change Larger (fun x : S => standard196.holds x)
  simpa only [standard196, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T196 (S := S))

def standard197 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩)))) (.atom ⟨3,2,false⟩)⟩

theorem standard197_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard197.holds := by
  change Larger (fun x : S => standard197.holds x)
  simpa only [standard197, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T197 (S := S))

def standard198 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩)))) (.atom ⟨2,4,false⟩)⟩

theorem standard198_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard198.holds := by
  change Larger (fun x : S => standard198.holds x)
  simpa only [standard198, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T198 (S := S))

def standard199 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨2,1,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,0,false⟩)))) (.atom ⟨4,2,true⟩)⟩

theorem standard199_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard199.holds := by
  change Larger (fun x : S => standard199.holds x)
  simpa only [standard199, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T199 (S := S))

def standard200 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,3,false⟩) (.atom ⟨4,1,false⟩))) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨0,4,false⟩))⟩

theorem standard200_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard200.holds := by
  change Larger (fun x : S => standard200.holds x)
  simpa only [standard200, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T200 (S := S))

def standard201 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩))) (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,3,false⟩))⟩

theorem standard201_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard201.holds := by
  change Larger (fun x : S => standard201.holds x)
  simpa only [standard201, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T201 (S := S))

def standard202 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩))) (.conj (.atom ⟨3,2,false⟩) (.atom ⟨4,2,false⟩))⟩

theorem standard202_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard202.holds := by
  change Larger (fun x : S => standard202.holds x)
  simpa only [standard202, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T202 (S := S))

def standard203 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,3,false⟩)))) (.atom ⟨3,2,false⟩)⟩

theorem standard203_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard203.holds := by
  change Larger (fun x : S => standard203.holds x)
  simpa only [standard203, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T203 (S := S))

def standard204 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩)))) (.atom ⟨3,2,false⟩)⟩

theorem standard204_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard204.holds := by
  change Larger (fun x : S => standard204.holds x)
  simpa only [standard204, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T204 (S := S))

def standard205 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩)))) (.atom ⟨4,2,false⟩)⟩

theorem standard205_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard205.holds := by
  change Larger (fun x : S => standard205.holds x)
  simpa only [standard205, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T205 (S := S))

def standard206 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨1,2,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,0,false⟩)))) (.atom ⟨3,2,false⟩)⟩

theorem standard206_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard206.holds := by
  change Larger (fun x : S => standard206.holds x)
  simpa only [standard206, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T206 (S := S))

def standard207 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨3,4,false⟩) (.atom ⟨2,3,false⟩))⟩

theorem standard207_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard207.holds := by
  change Larger (fun x : S => standard207.holds x)
  simpa only [standard207, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T207 (S := S))

def standard208 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨3,4,false⟩) (.atom ⟨2,4,false⟩))⟩

theorem standard208_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard208.holds := by
  change Larger (fun x : S => standard208.holds x)
  simpa only [standard208, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T208 (S := S))

def standard209 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨2,3,false⟩) (.atom ⟨2,4,false⟩))⟩

theorem standard209_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard209.holds := by
  change Larger (fun x : S => standard209.holds x)
  simpa only [standard209, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T209 (S := S))

def standard210 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨2,3,false⟩) (.atom ⟨4,3,false⟩))⟩

theorem standard210_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard210.holds := by
  change Larger (fun x : S => standard210.holds x)
  simpa only [standard210, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T210 (S := S))

def standard211 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,true⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩)))) (.atom ⟨2,3,false⟩)⟩

theorem standard211_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard211.holds := by
  change Larger (fun x : S => standard211.holds x)
  simpa only [standard211, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T211 (S := S))

def standard212 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.neg (.atom ⟨4,1,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,2,false⟩))) (.conj (.atom ⟨2,3,false⟩) (.atom ⟨2,4,false⟩))⟩

theorem standard212_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard212.holds := by
  change Larger (fun x : S => standard212.holds x)
  simpa only [standard212, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T212 (S := S))

def standard213 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.atom ⟨1,2,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,3,false⟩)⟩

theorem standard213_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard213.holds := by
  change Larger (fun x : S => standard213.holds x)
  simpa only [standard213, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T213 (S := S))

def standard214 : Matrix := ⟨[true,false,true,true],Edge.disj (.conj (.atom ⟨1,2,false⟩) (.conj (.atom ⟨0,1,false⟩) (Edge.disj (.neg (.atom ⟨3,0,false⟩)) (.neg (.atom ⟨4,0,false⟩))))) (.atom ⟨2,4,false⟩)⟩

theorem standard214_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard214.holds := by
  change Larger (fun x : S => standard214.holds x)
  simpa only [standard214, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T214 (S := S))

def standard215 : Matrix := ⟨[true,true,false,true],.conj (.neg (.atom ⟨1,0,true⟩)) (.conj (.neg (.atom ⟨4,0,false⟩)) (.conj (.atom ⟨3,0,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,3,false⟩))))⟩

theorem standard215_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard215.holds := by
  change Larger (fun x : S => standard215.holds x)
  simpa only [standard215, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T215 (S := S))

def standard216 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨3,2,false⟩) (.conj (.atom ⟨1,0,false⟩) (Edge.disj (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨1,2,false⟩))))⟩

theorem standard216_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard216.holds := by
  change Larger (fun x : S => standard216.holds x)
  simpa only [standard216, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T216 (S := S))

def standard217 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨3,2,false⟩) (.conj (.atom ⟨0,2,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,1,false⟩)) (.neg (.atom ⟨1,2,false⟩))))⟩

theorem standard217_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard217.holds := by
  change Larger (fun x : S => standard217.holds x)
  simpa only [standard217, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T217 (S := S))

def standard218 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨0,3,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard218_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard218.holds := by
  change Larger (fun x : S => standard218.holds x)
  simpa only [standard218, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T218 (S := S))

def standard219 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.atom ⟨1,0,false⟩)) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard219_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard219.holds := by
  change Larger (fun x : S => standard219.holds x)
  simpa only [standard219, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T219 (S := S))

def standard220 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,1,false⟩))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard220_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard220.holds := by
  change Larger (fun x : S => standard220.holds x)
  simpa only [standard220, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T220 (S := S))

def standard221 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨0,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨4,3,false⟩))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard221_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard221.holds := by
  change Larger (fun x : S => standard221.holds x)
  simpa only [standard221, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T221 (S := S))

def standard222 : Matrix := ⟨[true,true,false,true],Edge.disj (.conj (.neg (.atom ⟨1,3,false⟩)) (.atom ⟨2,3,false⟩)) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩)))⟩

theorem standard222_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard222.holds := by
  change Larger (fun x : S => standard222.holds x)
  simpa only [standard222, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T222 (S := S))

def standard223 : Matrix := ⟨[true,true,false,true],Edge.disj (.conj (.neg (.atom ⟨1,3,false⟩)) (.atom ⟨4,3,false⟩)) (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)))⟩

theorem standard223_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard223.holds := by
  change Larger (fun x : S => standard223.holds x)
  simpa only [standard223, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T223 (S := S))

def standard300 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard300_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard300.holds := by
  change Larger (fun x : S => standard300.holds x)
  simpa only [standard300, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T300 (S := S))

def standard301 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard301_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard301.holds := by
  change Larger (fun x : S => standard301.holds x)
  simpa only [standard301, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T301 (S := S))

def standard302 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,1,false⟩) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard302_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard302.holds := by
  change Larger (fun x : S => standard302.holds x)
  simpa only [standard302, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T302 (S := S))

def standard303 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨1,3,false⟩) (.atom ⟨0,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard303_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard303.holds := by
  change Larger (fun x : S => standard303.holds x)
  simpa only [standard303, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T303 (S := S))

def standard304 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard304_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard304.holds := by
  change Larger (fun x : S => standard304.holds x)
  simpa only [standard304, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T304 (S := S))

def standard305 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨0,4,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard305_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard305.holds := by
  change Larger (fun x : S => standard305.holds x)
  simpa only [standard305, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T305 (S := S))

def standard306 : Matrix := ⟨[true,false,true,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,3,false⟩) (.conj (.atom ⟨0,2,false⟩) (.atom ⟨0,1,false⟩)))) (.neg (.atom ⟨2,3,false⟩)))⟩

theorem standard306_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard306.holds := by
  change Larger (fun x : S => standard306.holds x)
  simpa only [standard306, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T306 (S := S))

def standard307 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,0,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard307_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard307.holds := by
  change Larger (fun x : S => standard307.holds x)
  simpa only [standard307, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T307 (S := S))

def standard308 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨2,4,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard308_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard308.holds := by
  change Larger (fun x : S => standard308.holds x)
  simpa only [standard308, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T308 (S := S))

def standard309 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard309_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard309.holds := by
  change Larger (fun x : S => standard309.holds x)
  simpa only [standard309, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T309 (S := S))

def standard310 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨4,2,false⟩) (Edge.disj (.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨0,2,false⟩)))) (.neg (.atom ⟨1,2,false⟩)))⟩

theorem standard310_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard310.holds := by
  change Larger (fun x : S => standard310.holds x)
  simpa only [standard310, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T310 (S := S))

def standard311 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨2,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,2,false⟩) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard311_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard311.holds := by
  change Larger (fun x : S => standard311.holds x)
  simpa only [standard311, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T311 (S := S))

def standard312 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨2,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.conj (.atom ⟨4,1,false⟩) (.atom ⟨4,0,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard312_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard312.holds := by
  change Larger (fun x : S => standard312.holds x)
  simpa only [standard312, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T312 (S := S))

def standard313 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨2,3,false⟩) (Edge.disj (.conj (.atom ⟨2,0,false⟩) (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩)))) (.neg (.atom ⟨1,3,false⟩)))⟩

theorem standard313_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard313.holds := by
  change Larger (fun x : S => standard313.holds x)
  simpa only [standard313, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T313 (S := S))

def standard314 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨3,2,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨0,2,false⟩))) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard314_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard314.holds := by
  change Larger (fun x : S => standard314.holds x)
  simpa only [standard314, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T314 (S := S))

def standard315 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨2,4,false⟩) (.conj (.atom ⟨4,3,false⟩) (Edge.disj (.conj (.atom ⟨2,1,false⟩) (.conj (.atom ⟨1,0,false⟩) (.atom ⟨0,3,false⟩))) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard315_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard315.holds := by
  change Larger (fun x : S => standard315.holds x)
  simpa only [standard315, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T315 (S := S))

def standard316 : Matrix := ⟨[true,true,false,true],.conj (.atom ⟨2,3,false⟩) (.conj (.atom ⟨4,2,false⟩) (Edge.disj (.conj (.atom ⟨1,0,false⟩) (.conj (.atom ⟨0,3,false⟩) (.atom ⟨4,1,false⟩))) (.neg (.atom ⟨1,3,false⟩))))⟩

theorem standard316_ok {S : Type u} [Frame S] [Extra S] :
    Larger (S := S) standard316.holds := by
  change Larger (fun x : S => standard316.holds x)
  simpa only [standard316, Matrix.holds, run, quantify, Bool.false_eq_true, ite_false, ite_true,
    Edge.disj_iff, Form.eval, Atom.eval, push_zero, push_succ] using (T316 (S := S))

def standards : List Matrix := [standard0,standard1,standard2,standard3,standard4,standard5,standard6,standard7,standard8,standard9,standard10,standard11,standard12,standard13,standard14,standard15,standard16,standard17,standard18,standard19,standard20,standard21,standard22,standard23,standard24,standard25,standard26,standard27,standard28,standard29,standard30,standard31,standard32,standard33,standard34,standard35,standard36,standard37,standard38,standard39,standard40,standard41,standard42,standard43,standard44,standard45,standard46,standard47,standard48,standard49,standard50,standard51,standard52,standard53,standard54,standard55,standard56,standard57,standard58,standard59,standard60,standard61,standard62,standard63,standard64,standard65,standard66,standard67,standard68,standard69,standard70,standard71,standard72,standard73,standard74,standard75,standard76,standard77,standard78,standard79,standard80,standard81,standard82,standard83,standard84,standard85,standard86,standard87,standard88,standard89,standard90,standard91,standard92,standard93,standard94,standard95,standard96,standard97,standard98,standard99,standard100,standard101,standard102,standard103,standard104,standard105,standard106,standard107,standard108,standard109,standard110,standard111,standard112,standard113,standard114,standard115,standard116,standard117,standard118,standard119,standard120,standard121,standard122,standard123,standard124,standard125,standard126,standard127,standard128,standard129,standard130,standard131,standard132,standard133,standard134,standard135,standard136,standard137,standard138,standard139,standard140,standard141,standard142,standard143,standard144,standard145,standard146,standard147,standard148,standard149,standard150,standard151,standard152,standard153,standard154,standard155,standard156,standard157,standard158,standard159,standard160,standard161,standard162,standard163,standard164,standard165,standard166,standard167,standard168,standard169,standard170,standard171,standard172,standard173,standard174,standard175,standard176,standard177,standard178,standard179,standard180,standard181,standard182,standard183,standard184,standard185,standard186,standard187,standard188,standard189,standard190,standard191,standard192,standard193,standard194,standard195,standard196,standard197,standard198,standard199,standard200,standard201,standard202,standard203,standard204,standard205,standard206,standard207,standard208,standard209,standard210,standard211,standard212,standard213,standard214,standard215,standard216,standard217,standard218,standard219,standard220,standard221,standard222,standard223,standard300,standard301,standard302,standard303,standard304,standard305,standard306,standard307,standard308,standard309,standard310,standard311,standard312,standard313,standard314,standard315,standard316]
theorem standards_ok {S : Type u} [Frame S] [Extra S] : Edge.Standards S standards := by
  unfold Edge.Standards standards
  refine List.forall_mem_cons.mpr ⟨standard0_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard1_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard2_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard3_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard4_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard5_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard6_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard7_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard8_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard9_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard10_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard11_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard12_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard13_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard14_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard15_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard16_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard17_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard18_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard19_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard20_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard21_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard22_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard23_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard24_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard25_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard26_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard27_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard28_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard29_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard30_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard31_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard32_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard33_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard34_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard35_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard36_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard37_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard38_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard39_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard40_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard41_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard42_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard43_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard44_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard45_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard46_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard47_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard48_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard49_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard50_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard51_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard52_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard53_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard54_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard55_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard56_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard57_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard58_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard59_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard60_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard61_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard62_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard63_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard64_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard65_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard66_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard67_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard68_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard69_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard70_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard71_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard72_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard73_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard74_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard75_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard76_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard77_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard78_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard79_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard80_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard81_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard82_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard83_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard84_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard85_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard86_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard87_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard88_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard89_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard90_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard91_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard92_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard93_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard94_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard95_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard96_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard97_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard98_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard99_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard100_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard101_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard102_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard103_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard104_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard105_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard106_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard107_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard108_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard109_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard110_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard111_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard112_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard113_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard114_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard115_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard116_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard117_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard118_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard119_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard120_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard121_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard122_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard123_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard124_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard125_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard126_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard127_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard128_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard129_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard130_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard131_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard132_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard133_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard134_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard135_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard136_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard137_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard138_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard139_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard140_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard141_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard142_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard143_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard144_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard145_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard146_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard147_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard148_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard149_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard150_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard151_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard152_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard153_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard154_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard155_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard156_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard157_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard158_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard159_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard160_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard161_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard162_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard163_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard164_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard165_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard166_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard167_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard168_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard169_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard170_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard171_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard172_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard173_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard174_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard175_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard176_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard177_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard178_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard179_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard180_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard181_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard182_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard183_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard184_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard185_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard186_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard187_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard188_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard189_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard190_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard191_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard192_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard193_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard194_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard195_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard196_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard197_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard198_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard199_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard200_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard201_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard202_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard203_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard204_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard205_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard206_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard207_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard208_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard209_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard210_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard211_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard212_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard213_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard214_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard215_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard216_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard217_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard218_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard219_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard220_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard221_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard222_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard223_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard300_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard301_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard302_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard303_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard304_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard305_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard306_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard307_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard308_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard309_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard310_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard311_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard312_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard313_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard314_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard315_ok,?_⟩
  refine List.forall_mem_cons.mpr ⟨standard316_ok,?_⟩
  simp

end Rayo.BoundaryProofs
