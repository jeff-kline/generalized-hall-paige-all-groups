require 'json'
require 'digest'
def check(x)
 raise "failed at #{caller.first}" unless x
end
s=File.binread("../data/CompleteDatabase")
check Digest::SHA256.hexdigest(s)=="8ce74de1bbd8daf68ddd563ac97d0cc2c0f80ec3ba68a5d85947b76b80154c57"
T={}
s.gsub(/\\\r?\n/,"").split("rec(").each{|r|
 g=r[/\bname := "([^"]+)"/,1];next unless g=='M'
 check !T.key?(g)
 T[g]=JSON.parse(r.split("mats := ")[1].split(" )")[0])
}
a=T['M'];r=[1,27143910000,11707448673375,2031941058560000,91569524834304000,1102935324621312000,1254793905192960000,30434513446055706624,64353605265653760000]
h=2*4154781481226426191177580544000000
check r.sum*h==808017424794512875886459904961710757005754368000000000
check r==a.map{|m|m[0].sum} && r.all?{|z|h%z==0}
(1..8).each{|i|
 check a[i][i][i]>0
 s=h/r[i];q=i<=2 ? 2 : 1
 check s%(q*q*2)==0 && r[i]*q%2==0
 check ((r[i]*q/2).odd? == (i==2))
}
check a[3][2][2]==9646899200 && a[7][6][6]==398320810992599040
puts "Monster ranks and ordinary cell arithmetic passed"
check h/r[1]==306129918735099415756800 && h/r[2]==709767191322427392000
check h/r[3]==4089470473293004800 && h/r[4]==90745943887872000
check h/r[7]==273030912000000
check r[5]%r[1]!=0 && r[5]==94208*r[2]
check 2**25*4157776806543360000==196560*(h/r[2])
check 5*94208>2*196560
check r[8]%r[2]!=0 && r[8]==2370830336*r[1]
check h==27143910000*(h/r[1])
n=r[1];k=r[8]/r[1]
check 2048*k**3>n**3 && r[8]==n*k
puts "Local counts passed. Triangle bound 2048*k^3=#{2048*k**3} > N^3=#{n**3}"
f=7*19*31*47
check r[3]==2**24*625*f && r[2]==3*805545*25*f
check (2**24-1)/3>=805545
t=2**13*9*23*31*47
check r[7]==6*324*t*4096*1547 && r[6]==6*18*t*4702500 && t%4==0
taken=Array.new(1547,false);counts=Hash.new(0)
(1..773).each{|j|
 next if taken[j]
 b=j;m=0
 loop do
 check !taken[b];taken[b]=true;m+=1;b=2*b%1547;b=[b,1547-b].min;break if j==b
 end
 counts[m]+=1
}
w={24=>7,12=>1,6=>1,4=>2}
check w.all?{|m,k|counts[m]>=k}
check w.sum{|m,k|2*m*k}+1==389
check (1013*1547+389)*3==4702500 && (4096-1)/3>=1014
puts "Layer products passed with doubling cycles #{counts}"
