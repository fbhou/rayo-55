import EdgeProofs.Run000
import EdgeProofs.Run001
import EdgeProofs.Run002
import EdgeProofs.Run003
import EdgeProofs.Run004
import EdgeProofs.Run005
import EdgeProofs.Run006
import EdgeProofs.Run007
import EdgeProofs.Run008
import EdgeProofs.Run009
import EdgeProofs.Run010
import EdgeProofs.Run011
import EdgeProofs.Run012
import EdgeProofs.Run013
import EdgeProofs.Run014
import EdgeProofs.Run015
import EdgeProofs.Run016
import EdgeProofs.Run017
import EdgeProofs.Run018
import EdgeProofs.Run019
import EdgeProofs.Run020
import EdgeProofs.Run021
import EdgeProofs.Run022
import EdgeProofs.Run023
import EdgeProofs.Run024
import EdgeProofs.Run025
import EdgeProofs.Run026
import EdgeProofs.Run027
import EdgeProofs.Run028
import EdgeProofs.Run029
import EdgeProofs.Run030
import EdgeProofs.Run031
import EdgeProofs.Run032
import EdgeProofs.Run033
import EdgeProofs.Run034
import EdgeProofs.Run035
import EdgeProofs.Run036
import EdgeProofs.Run037
import EdgeProofs.Run038

open Rayo55 Rayo Rayo.Checker Rayo.Edge
universe u
namespace Rayo.BoundaryProofs

theorem enumeration {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Done S 0 538 :=
  (.join (.join (.join (.join (.join (Run000 h)
    (Run001 h))
    (.join (Run002 h)
    (Run003 h)))
    (.join (.join (Run004 h)
    (Run005 h))
    (.join (Run006 h)
    (.join (Run007 h)
    (Run008 h)))))
    (.join (.join (.join (Run009 h)
    (Run010 h))
    (.join (Run011 h)
    (.join (Run012 h)
    (Run013 h))))
    (.join (.join (Run014 h)
    (Run015 h))
    (.join (Run016 h)
    (.join (Run017 h)
    (Run018 h))))))
    (.join (.join (.join (.join (Run019 h)
    (Run020 h))
    (.join (Run021 h)
    (.join (Run022 h)
    (Run023 h))))
    (.join (.join (Run024 h)
    (Run025 h))
    (.join (Run026 h)
    (.join (Run027 h)
    (Run028 h)))))
    (.join (.join (.join (Run029 h)
    (Run030 h))
    (.join (Run031 h)
    (.join (Run032 h)
    (Run033 h))))
    (.join (.join (Run034 h)
    (Run035 h))
    (.join (Run036 h)
    (.join (Run037 h)
    (Run038 h)))))))

theorem tested_of_exceptions {S : Type u} [Frame S] [Images S] [Unions S]
    (h : AllLarger S exceptions) : Edge.Tested S Edge.all.flatten :=
  (enumeration h).total (by native_decide)

end Rayo.BoundaryProofs
