import Proofs.Run000
import Proofs.Run001
import Proofs.Run002
import Proofs.Run003
import Proofs.Run004
import Proofs.Run005
import Proofs.Run006
import Proofs.Run007
import Proofs.Run008
import Proofs.Run009
import Proofs.Run010
import Proofs.Run011
import Proofs.Run012
import Proofs.Run013
import Proofs.Run014
import Proofs.Run015
import Proofs.Run016
import Proofs.Run017
import Proofs.Run018
import Proofs.Run019
import Proofs.Run020
import Proofs.Run021
import Proofs.Run022
import Proofs.Run023
import Proofs.Run024
import Proofs.Run025
import Proofs.Run026
import Proofs.Run027
import Proofs.Run028
import Proofs.Run029
import Proofs.Run030
import Proofs.Run031
import Proofs.Run032
import Proofs.Run033
import Proofs.Run034
import Proofs.Run035
import Proofs.Run036
import Proofs.Run037
import Proofs.Run038
import Proofs.Run039
import Proofs.Run040
import Proofs.Run041
import Proofs.Run042
import Proofs.Run043
import Proofs.Run044
import Proofs.Run045
import Proofs.Run046
import Proofs.Run047
import Proofs.Run048
import Proofs.Run049
import Proofs.Run050
import Proofs.Run051

open Rayo55 Rayo Rayo.Checker Rayo.Checker.Tape
universe u
namespace Rayo.Proofs

theorem enumeration {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Done S 0 613 :=
  (.join (.join (.join (.join (.join (Run000 h)
    (.join (Run001 h)
    (Run002 h)))
    (.join (Run003 h)
    (.join (Run004 h)
    (Run005 h))))
    (.join (.join (Run006 h)
    (.join (Run007 h)
    (Run008 h)))
    (.join (.join (Run009 h)
    (Run010 h))
    (.join (Run011 h)
    (Run012 h)))))
    (.join (.join (.join (Run013 h)
    (.join (Run014 h)
    (Run015 h)))
    (.join (Run016 h)
    (.join (Run017 h)
    (Run018 h))))
    (.join (.join (Run019 h)
    (.join (Run020 h)
    (Run021 h)))
    (.join (.join (Run022 h)
    (Run023 h))
    (.join (Run024 h)
    (Run025 h))))))
    (.join (.join (.join (.join (Run026 h)
    (.join (Run027 h)
    (Run028 h)))
    (.join (Run029 h)
    (.join (Run030 h)
    (Run031 h))))
    (.join (.join (Run032 h)
    (.join (Run033 h)
    (Run034 h)))
    (.join (.join (Run035 h)
    (Run036 h))
    (.join (Run037 h)
    (Run038 h)))))
    (.join (.join (.join (Run039 h)
    (.join (Run040 h)
    (Run041 h)))
    (.join (Run042 h)
    (.join (Run043 h)
    (Run044 h))))
    (.join (.join (Run045 h)
    (.join (Run046 h)
    (Run047 h)))
    (.join (.join (Run048 h)
    (Run049 h))
    (.join (Run050 h)
    (Run051 h)))))))

theorem covered_count : jobs.length ≤ 613 := by native_decide

theorem lower_of_exceptions {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllAvoid S exceptions) : Lower S 54 :=
  Rules.lower_of_tested ((enumeration h).all covered_count)

end Rayo.Proofs
